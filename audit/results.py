"""Compare the independent arithmetic outputs with the checked snapshot."""
from pathlib import Path
import json
import check, classify, labels, pari_checks, fields, colour, twins, spectrum, threshold, inert, theta, critical_points


def all_results():
    result = dict(
        integer=check.run(),
        classification=classify.run(),
        prime_labels=[labels.label_tests(n) for n in range(1,5)],
        tilt=labels.test_tilt(),
        pari=pari_checks.run(),
        fields=fields.run(),
        colouring=colour.run(),
        pairs=twins.run(),
        spectrum=spectrum.run(),
        threshold=threshold.run(),
        inert=inert.run(),
        theta=theta.run(),
        active_characters=critical_points.run(),
    )
    return json.loads(json.dumps(result))


if __name__=='__main__':
    path = Path(__file__).with_suffix('.json')
    actual = all_results()
    expected = json.loads(path.read_text(encoding='utf-8'))
    print('Local PARI',actual['pari'].pop('pari'))
    print('Reference PARI',expected['pari'].pop('pari'))
    check.require(actual==expected,'Arithmetic output mismatch')
    print('Arithmetic outputs agree.')
