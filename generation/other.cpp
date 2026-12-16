#define main zero_embedded_main
#include "zero.cpp"
#undef main
int main(int argc,char** argv){
    assert(argc==3);
    for(int i=0;i<42;i++)Z[i]=expmod(22,expmod(3,i,43),q);
    ifstream s(argv[1]);string header;getline(s,header);assert(s);int a,m,c=0;
    ofstream out(argv[2]);
    while(s>>a>>m){
        assert(m<42);
        Heuristic h;
        int k=h.search(a,0,.99);assert(k==1||k==2);
        out<<a<<" "<<k;
        for(int x:h.win)out<<" "<<x;
        out<<"\n";c++;
    }
    assert(c==11);
    cout<<"CONTROL complete="<<c<<endl;
}
