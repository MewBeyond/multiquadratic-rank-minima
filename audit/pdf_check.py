"""Check the typeset paper. Optionally add an explicit map for the GB1 credit."""
from pathlib import Path
import argparse
import hashlib
import re
import unicodedata
import pymupdf as pdf

ROOT=Path(__file__).resolve().parents[1]
PAPER=ROOT/'paper'/'main.pdf'
HAN='由与一起完成'
# The Fandol Song font used by the TeX distribution has Adobe-GB1 CIDs.
CIDS=(0x10ae,0x10d0,0x1042,0x0c0f,0x0e9b,0x04ee)


def require(ok,msg):
    if not ok:
        raise ValueError(msg)


def cmap():
    pairs='\n'.join(f'<{cid:04X}> <{ord(char):04X}>' for cid,char in zip(CIDS,HAN))
    return ('''/CIDInit /ProcSet findresource begin
12 dict begin
begincmap
/CIDSystemInfo << /Registry (Adobe) /Ordering (UCS) /Supplement 0 >> def
/CMapName /FandolCredit-UCS def
/CMapType 2 def
1 begincodespacerange
<0000> <FFFF>
endcodespacerange
6 beginbfchar
''' + pairs + '''
endbfchar
endcmap
CMapName currentdict /CMap defineresource pop
end
end
''').encode('ascii')


def fingerprints(doc):
    # The Unicode mapping and the metadata are the only intended changes.
    return [hashlib.sha256(page.get_pixmap(matrix=pdf.Matrix(1.25,1.25),
                                          alpha=False).samples).hexdigest()
            for page in doc]


def finish(src,dst):
    require(src.resolve()!=dst.resolve(),'Choose distinct source and destination files.')
    with pdf.open(src) as d:
        before=fingerprints(d)
        meta=d.metadata
        meta['creationDate']=meta['modDate']=''
        d.set_metadata(meta)
        fonts={f[0] for p in d for f in p.get_fonts() if 'FandolSong' in f[3]}
        require(len(fonts)==1,'Unexpected credit font')
        f=next(iter(fonts))
        if d.xref_get_key(f,'ToUnicode')[0]=='null':
            pairs=[(u,cid) for page in d for span in page.get_texttrace()
                   if 'FandolSong' in span['font'] for u,cid,*_ in span['chars']]
            require([cid for u,cid in pairs]==list(CIDS),'Unexpected Fandol Song glyph order')
            require(''.join(chr(u) for u,cid in pairs)==HAN,'Unexpected GB1 decoding')
            x=d.get_new_xref()
            d.update_object(x,'<<>>')
            d.update_stream(x,cmap())
            d.xref_set_key(f,'ToUnicode',f'{x} 0 R')
        # Build the file ID from the normalized document. This removes the
        # engine's run-dependent identifier without dropping the trailer ID.
        def set_id(value):
            d.xref_set_key(-1,'ID',f'[<{value}><{value}>]')
        opts=dict(garbage=3,deflate=True,no_new_id=True)
        set_id('0'*32)
        set_id(hashlib.sha256(d.tobytes(**opts)).hexdigest()[:32])
        d.save(dst,**opts)
    with pdf.open(dst) as d:
        require(fingerprints(d)==before,'Change to rendered content')
        print('Identical rendered content on',len(d),'pages')


def check(path):
    with pdf.open(path) as d:
        require(len(d)==55 and len(d.get_toc())==52,'Page or section count')
        require(d.metadata['author']=='Gemini 4 Neon and GPT-6.3 Astra','Credit metadata')
        require(d.embfile_count()==0 and not d.is_encrypted,'Document structure')
        fonts=set()
        internal=external=0
        for p in d:
            require(abs(p.rect.width-595.28)<0.1 and abs(p.rect.height-841.89)<0.1,'A4 page')
            require(not p.get_images(full=True),'Unexpected image')
            t=p.get_text()
            require('\ufffd' not in t and '\0' not in t and '??' not in t,'Unresolved glyph or reference')
            if p.number==0:
                line=''.join(unicodedata.normalize('NFKC',t).split())
                require('由Gemini4Neon与GPT-6.3Astra一起完成' in line,'Credit text')
            for f in p.get_fonts():
                fonts.add(f[0])
            for link in p.get_links():
                if 'uri' in link:
                    require(link['uri'].startswith('https://'),'External link scheme')
                    external+=1
                else:
                    require(0<=link.get('page',-1)<len(d),'Internal link target')
                    internal+=1
        for x in fonts:
            require(d.extract_font(x)[-1] and d.xref_get_key(x,'ToUnicode')[0]=='xref',
                    'Font embedding or Unicode map')
        print(len(d),'A4 pages,',len(fonts),'embedded fonts with Unicode maps,',
              internal,'internal links,',external,'external links')


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--finish',nargs=2,metavar=('INPUT','OUTPUT'),type=Path)
    p.add_argument('--log',type=Path)
    a=p.parse_args()
    if a.log:
        msgs=re.findall(r'(?im)^.*(?:warning:|overfull|underfull|missing character).*$|^!.*$',
                        a.log.read_text(encoding='utf-8',errors='replace'))
        require(not msgs,str(msgs[:3]))
    if a.finish:
        finish(*a.finish)
    check(a.finish[1] if a.finish else PAPER)
