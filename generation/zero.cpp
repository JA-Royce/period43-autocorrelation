// Heuristic, certificate-producing reduction, NO inference from floating comparisons.
// Sum-1 x with P=947 delta-22 would force the 21-root kernel to be x R.
#include <array>
#include <algorithm>
#include <iostream>
#include <fstream>
#include <cassert>
#include <cmath>
#include <string>
#include <vector>
#include <cstdint>
using namespace std;
constexpr int n=42,q=947;
using Vec=array<int,n>;
using Rows=array<Vec,n>;
using Row=array<double,n>;
int expmod(int a,int k,int m){
    int z=1;while(k){if(k&1)z=z*a%m;k>>=1;a=a*a%m;}return z;
}
int centered(int a){int b=a%q;return b>473?b-q:b< -473?b+q:b;}
int Z[42];
Rows lattice(int mask,int rot){
    // Polynomial F of the chosen 21 roots. Use rows x^i F mod q, i < 21,
    // reduced to systematic form [P | I]. Rotate the exponents if retrying.
    Vec f{};f[0]=1;
    for(int j=0;j<21;j++){
        int t=Z[(j+21*((mask>>j)&1)+rot)%42];
        for(int i=j+1;i>0;i--)f[i]=centered(f[i-1]-t*f[i]);
        f[0]=centered(-t*f[0]);
    }
    Rows B{};
    for(int j=0;j<21;j++){
        B[j][j]=q;
        auto& a=B[21+j];for(int i=0;i<=21;i++)a[i+j]=f[i];
        for(int i=21;i<21+j;i++){
            int x=a[i];if(x)for(int l=0;l<21;l++)a[l]=centered(a[l]-x*B[i][l]);
            a[i]=0;
        }
    }
    return B;
}
const int64_t U=1000000;
int witness(const Vec& v){
    int64_t t=0,s=0;for(int x:v){t+=x;s+=int64_t(x)*x;}
    int64_t tr=43*s-t*t;int a=(t%43+43)%43;
    if(tr<=0||tr%q)return -1;
    if(tr<q*a*(43-a))return 1;
    if(tr==q*42)return 2;
    return 0;
}
struct Heuristic{
    array<Row,n> mu{};
    Row d{};
    Rows b;
    Vec win{};
    int swaps=0,steps=0;
    bool reduce(int i,int j){
        double z=mu[i][j];if(fabs(z)<=.50000001)return true;
        if(!(fabs(z)<2000000))return false;
        int f=int(nearbyint(z));
        for(int h=0;h<n;h++){
            int64_t x=int64_t(b[i][h])-int64_t(f)*b[j][h];
            if(x>U||x< -U)return false;
            b[i][h]=int(x);
        }
        mu[i][j]-=f;
        for(int h=0;h<j;h++)mu[i][h]-=f*mu[j][h];
        return true;
    }
    int search(int mask,int rot,double delta){
        b=lattice(mask,rot);
        for(int i=0;i<n;i++){
            d[i]=i<21?q*q:1;
            if(i>=21)for(int j=0;j<21;j++)mu[i][j]=b[i][j]/double(q);
        }
        int i=1;
        while(i<n && ++steps<20000){
            int j=i-1;
            if(!reduce(i,j))return 0;
            double u=mu[i][j],v=d[i]+u*u*d[j];
            if(!(v>0.))return 0;
            if(v<delta*d[j]){
                double z=d[j]/v;double y=u*z;
                d[i]*=z;d[j]=v;
                swap(b[i],b[j]);mu[i][j]=y;
                for(int h=0;h<j;h++)swap(mu[i][h],mu[j][h]);
                for(int h=i+1;h<n;h++){
                    double a=mu[h][i];mu[h][i]=mu[h][j]-u*a;
                    mu[h][j]=a+y*mu[h][i];
                }
                swaps++;
                if(j==0){int k=witness(b[0]);if(k>0){win=b[0];return k;}}
                i=max(1,j);
            }else{
                for(int k=j-1;k>=0;k--)if(!reduce(i,k))return 0;
                int k=witness(b[i]);if(k>0){win=b[i];return k;}
                i++;
            }
        }
        // The search can fail. The caller will not count an unchecked row.
        return 0;
    }
};
int main(int argc,char** argv){
    assert(argc==7);
    for(int i=0;i<42;i++)Z[i]=expmod(22,expmod(3,i,43),q);
    ifstream s(argv[1]);string hdr;getline(s,hdr);assert(s);
    int a,m;vector<int> rows;
    while(s>>a>>m)if(m==42)rows.push_back(a);
    assert(rows.size()==49929);
    int start=stoi(argv[2]),stop=stoi(argv[3]),stride=stoi(argv[4]);
    int mode=stoi(argv[5]);assert(mode>=0&&mode<=5);
    assert(start>=0&&stop<=int(rows.size())&&stop>start&&stride>=1);
    ofstream out(argv[6]);int cnt[3]={},tot=0;int64_t steps=0,swaps=0;
    for(int j=start;j<stop;j+=stride){
        int mask=rows[j];Heuristic h;
        int k=h.search(mask,(mode*13)%42,mode==0?.756:mode==1?.9:.991);
        if(k){
            Vec v{};int g;
            // Recover the original roots. B(t^g) vanishes when t^g is a rotated root.
            g=expmod(3,(mode*13)%42,43);
            int y[43]={};
            for(int r=0;r<n;r++)y[r*g%43]=h.win[r];
            for(int r=0;r<n;r++)v[r]=y[r]-y[42];
            assert(witness(v)==k);h.win=v;
        }
        out<<mask<<" "<<k;
        if(k)for(int x:h.win)out<<" "<<x;
        out<<"\n";
        cnt[k]++;tot++;steps+=h.steps;swaps+=h.swaps;
        if(steps>220000000)return 9;
    }
    cout<<"MODE "<<mode<<" count="<<tot<<" bound="<<cnt[1]<<" unit="<<cnt[2]<<" unresolved="<<cnt[0]<<" steps="<<steps<<" swaps="<<swaps<<endl;
    return 0;
}
