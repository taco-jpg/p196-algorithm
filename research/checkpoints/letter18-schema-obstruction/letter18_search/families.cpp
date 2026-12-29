#define main scanner_main
#include "scan.cpp"
#undef main

int main(int argc,char**argv) {
    if(argc!=4) { cerr<<"hitfile maxlength slope\n";return 2; }
    ifstream in(argv[1]);
    int maxlen=stoi(argv[2]),slope=stoi(argv[3]);
    string line;
    while(getline(in,line)) {
        istringstream row(line);
        string tag,original,candidate;
        int t,cut,len,offset;
        if(!(row>>tag>>t>>cut>>len>>offset>>original>>candidate)||tag!="HIT") continue;
        cout<<"FAMILY "<<t<<' '<<cut<<' '<<original<<" d1="<<offset;
        for(int m=2;m<=maxlen;++m) {
            Word w=original;
            w.insert(cut,m,'s');
            int d=first_unsafe(w,100+slope*m);
            cout<<' '<<m<<':'<<d;
        }
        cout<<'\n'<<flush;
    }
}
