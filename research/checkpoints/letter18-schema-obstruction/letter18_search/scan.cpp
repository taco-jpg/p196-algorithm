#include <bits/stdc++.h>
using namespace std;
using Word = string;

// Original folded arithmetic from the project's second/core.hpp, expressed
// locally so this new bounded search is independent of mutable include paths.
Word next_word(const Word& w) {
    int k = int(w.size())-1;
    int n = 2*k + (w.back()!='A');
    int carry = 0;
    vector<unsigned char> digits(n+1);
    for (int i=0; i<n; ++i) {
        int v = (i<k ? w[i]-'a' :
                 i==k && w.back()!='A' ? 2*(w.back()-'B') : w[n-1-i]-'a') + carry;
        digits[i] = v%10;
        carry = v/10;
    }
    if (carry) digits[n++]=carry;
    Word out(n/2+1, 'A');
    for (int i=0; i<n/2; ++i) out[i]='a'+digits[i]+digits[n-1-i];
    if (n%2) out.back()='B'+digits[n/2];
    return out;
}

bool unsafe_word(const Word& w) {
    bool low = w.back()<='F';
    bool eleven = w.front()=='l' && w.back()<='B';
    for (size_t j=0;j+1<w.size();++j) {
        low &= w[j]<='j';
        eleven &= w[j]=='l'||w[j]=='a';
    }
    return low || eleven;
}

int first_unsafe(Word w, int depth) {
    for (int i=0;i<=depth;++i) {
        if (unsafe_word(w)) return i;
        if (i<depth) w=next_word(w);
    }
    return -1;
}

int main(int argc,char**argv) {
    if(argc!=5) { cerr<<"start end length horizon\n";return 2; }
    int first=stoi(argv[1]),last=stoi(argv[2]),length=stoi(argv[3]),depth=stoi(argv[4]);
    if (first<0 || last<first || length<1 || depth<0) return 2;
    Word original="hK";
    size_t tests=0,hits=0;
    for(int t=0;t<=last;++t) {
        if(t>=first) {
            for(int cut=0;cut<int(original.size());++cut) {
                if(cut && original[cut-1]=='s') continue;
                // Existing power-refinement scans already replaced runs of s
                // through length 12 at times 0..95. Avoid overlapping them.
                if(t<=95 && length<=11 && original[cut]=='s') continue;
                Word candidate=original;
                candidate.insert(cut,length,'s');
                ++tests;
                int d=first_unsafe(candidate,depth);
                if(d>=0) {
                    ++hits;
                    cout<<"HIT "<<t<<' '<<cut<<' '<<length<<' '<<d<<' '<<original<<' '<<candidate<<'\n'<<flush;
                }
            }
            if(t==first || t==last || t%25==0)
                cerr<<"PROGRESS "<<t<<" tests="<<tests<<" hits="<<hits<<'\n'<<flush;
        }
        if(t<last) original=next_word(original);
    }
    cout<<"COMPLETE start="<<first<<" end="<<last<<" length="<<length<<" horizon="<<depth<<" tests="<<tests<<" hits="<<hits<<'\n';
    return 0;
}
