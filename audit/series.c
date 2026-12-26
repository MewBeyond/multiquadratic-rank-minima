/* Exact power series multiplication for the optional second coefficient check.
   The caller supplies 7*n/2 unsigned words and k signed words.  The three
   products use q^2 as variable, with one q factored out of the odd series.
   A 32-bit unsigned word and an unsigned type of at least 64 bits are used. */
typedef unsigned int U;
typedef unsigned long long W;
#define MOD 2013265921u

static U add(U x,U y) {
    U v=x+y;
    return v>=MOD ? v-MOD : v;
}
static U sub(U x,U y) {
    return x>=y ? x-y : x+MOD-y;
}
static U mul(U x,U y) {
    return (U)(((W)x*y)%MOD);
}
static U power(U x,U n) {
    U y=1;
    for (;n;n>>=1) {
        if (n&1) y=mul(x,y);
        x=mul(x,x);
    }
    return y;
}
static void roots(U *r,U h,int inverse) {
    U e=(MOD-1)/(2*h);
    U z=power(31,inverse ? MOD-1-e : e);
    r[0]=1;
    for (U i=1;i<h;i++) r[i]=mul(r[i-1],z);
}
/* A decimation in frequency followed by the inverse decimation in time
   keeps the frequency indices in the same order in all three products. */
static void forward(U *x,U *r,U n) {
    for (U h=n/2;h;h>>=1) {
        roots(r,h,0);
        for (U i=0;i<n;i+=2*h) for (U j=0;j<h;j++) {
            U a=x[i+j], b=x[i+j+h];
            x[i+j]=add(a,b);
            x[i+j+h]=mul(sub(a,b),r[j]);
        }
    }
}
static void inverse(U *x,U *r,U n) {
    for (U h=1;h<n;h*=2) {
        roots(r,h,1);
        for (U i=0;i<n;i+=2*h) for (U j=0;j<h;j++) {
            U a=x[i+j], b=mul(x[i+j+h],r[j]);
            x[i+j]=add(a,b);
            x[i+j+h]=sub(a,b);
        }
    }
    U inv=power(n,MOD-2);
    for (U i=0;i<n;i++) x[i]=mul(x[i],inv);
}
/* Odd exponents contribute to D with a sign. Even exponents contribute
   to E with the specified multiplier. We count both signs of each variable. */
static void binary(U *d,U *e,U k,U a,U b,int weight) {
    for (U x=0;a*x*x<2*k;x++) {
        U t=a*x*x;
        for (U y=0;t+b*y*y<2*k;y++) {
            U m=t+b*y*y, i=m>>1;
            U v=(x?2u:1u)*(y?2u:1u);
            if (m&1) d[i]=(x&1) ? add(d[i],v) : sub(d[i],v);
            else if (weight>0) e[i]=add(e[i],v*(U)weight);
            else e[i]=sub(e[i],v*(U)(-weight));
        }
    }
}

#ifdef _WIN32
__declspec(dllexport)
#endif
int series(U n,U k,U *work,int *out) {
    if (sizeof(U)!=4 || sizeof(W)<8 || !work || !out || !k || k>33554432 ||
        n<2*k || n>(1u<<26) || (n&(n-1))) return 1;
    U *d=work, *e=d+n, *z=e+n, *r=z+n;
    for (U j=0;j<n;j++) z[j]=0;
    for (int i=0;i<3;i++) {
        for (U j=0;j<n;j++) d[j]=e[j]=0;
        if (i==0) binary(d,e,k,1,5,1);
        if (i==1) {
            binary(d,e,k,1,25,-3);
            binary(d,e,k,2,50,2);
            binary(d,e,k,10,10,2);
        }
        if (i==2) binary(d,e,k,5,25,5);
        forward(d,r,n);
        forward(e,r,n);
        for (U j=0;j<n;j++) z[j]=add(z[j],mul(d[j],e[j]));
    }
    inverse(z,r,n);
    for (U j=0;j<k;j++) {
        int v=z[j]>MOD/2 ? -(int)(MOD-z[j]) : (int)z[j];
        int bound=8*(int)(2*j+1);
        if (v%4 || v>bound || v< -bound) return 2;
        out[j]=v/4;
    }
    return 0;
}
