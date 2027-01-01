/* Decimal reverse-add: exact driven-center recurrence and carry oscillation.
   For every positive finite seed, at each fixed depth k=1,...,5, the carry
   exiting the true middle into the leading k digits is 0 and 1 infinitely
   often (continue reverse-add even if a palindrome occurs).

   Proof: write the full word as B W A, |B|=|A|=k, |W|=w>=4. The
   paired outer sums s_i, i=0 outermost, determine the new outer digits
   given h (carry leaving W). The low carry c into W is obtained scanning
   s from outside in, starting at 0. The high scan runs inside out starting
   at h. Its final carry g is the genuine width growth bit. Let d be the
   innermost high output digit (used only if g=1). With M=10^w and R the
   width-w reversal, W_next = W+R(W)+c-h*M + g*d*M; w_next=w+g.
   This formula includes the true center, and does not approximate reversal.

   If h is constant, the outer-sum sequence eventually cycles in a finite
   deterministic graph. For h=1 put X=M-1-W, otherwise X=W. Then for both
   cases, the exact center dynamics is Y=X+R(X)+e<M, X_next=Y+g*z*M,
   with e=c,z=d for h=0, and e=1-c,z=9-d for h=1. Thus X_next is a
   recursively generated padded decimal word. If its endpoint digits are
   a,b, then a+b+u<10 for some u in {0,1}, and the new endpoints are
   (g ? z : a+b+u, (a+b+e)%10). This is a necessary condition, not an
   assumption that the internal carries are independent or realizable.

   Exhaustively enumerate all cycles of outer sums; propagate all 100
   possible endpoint pairs around each cycle until the set empties or
   stabilizes. The only surviving cycle is k=1,h=0,s=3,6,12, with stable
   endpoints at phase 3 equal to {(2,0),(2,9)}. Since the following center
   addition must not overflow, the second pair is impossible. Each later
   phase-3 center therefore starts 2, ends 0. The previous phase 12
   inserted 2 and used e=1: its residual ends 0 and has no overflow,
   hence its outer raw sum was 9 and its leading digit was 9. The phase-3
   center consequently starts 29. Write it as X. After two flat additions
   its last digit must be 4: after the first it is 2; after the second
   it is either 4 or 5, and the third addition (e=1) must end in 0 with
   no overflow, requiring outer sum 9. If the first output starts 3,
   the second output ends 5 and starts >=5, so its outer sum >=10,
   impossible. Thus the first output starts and ends 2. As X starts 29,
   avoiding a carry into its first digit forces its second raw sum to
   be exactly 9 with zero incoming high carry. The first output has
   second digits 9 on both sides (low outer carry is also zero). The
   second flat addition makes both those second digits at least 8.
   Its outer sum must be 9, but its second raw sum >=16 forces high
   carry 1 into the outermost column in the third addition, overflow.
   Contradiction. Width eventually >=2*k+4 since F(n)>n for n>0.

   No existence theorem for a decimal Lychrel is claimed. This excludes
   eventual constant cut-carry at the tested depths, for ALL finite seeds.
   Build: g++ -std=c++17 -O2 recursive_center_carry.cpp -o check && ./check
*/
#include <array>
#include <bitset>
#include <cassert>
#include <iostream>
#include <vector>
#include <algorithm>
using namespace std;
struct Drive {int e,z,g;};
struct Step {int next;Drive drive;};
Step step(int id,int k,int h){
    int s[5],a[5],b[5],x=id,c=0;
    for(int i=0;i<k;i++){s[i]=x%19;x/=19;a[i]=(s[i]+c)%10;c=(s[i]+c)/10;}
    int r=h;
    for(int i=k-1;i>=0;i--){b[i]=(s[i]+r)%10;r=(s[i]+r)/10;}
    int d=b[k-1],g=r;
    if(g){for(int i=k-1;i>0;i--)b[i]=b[i-1];b[0]=1;}
    int j=0;
    for(int i=k-1;i>=0;i--)j=19*j+a[i]+b[i];
    assert(j%19!=0);
    return {j,{h?1-c:c,h?9-d:d,g}};
}
using End=bitset<100>;
End advance(End st,Drive d){
    End next;
    for(int a=0;a<10;a++)for(int b=0;b<10;b++)if(st[10*a+b])
        for(int u=0;u<=1;u++)if(a+b+u<10)
            next.set(10*(d.g?d.z:a+b+u)+(a+b+d.e)%10);
    return next;
}
End stable(const vector<int>& cycle,int k,int h){
    End st;st.set();
    for(int pass=0;pass<=100;pass++){
        End old=st;
        for(int s:cycle)st=advance(st,step(s,k,h).drive);
        assert((st&~old).none());
        if(st.none()||st==old)return st;
    }
    assert(false);return {};
}
int main(){
    int expected[2][5]={{3,3,1,5,6},{3,2,2,9,11}};
    int N=1,exceptions=0;
    for(int k=1;k<=5;k++){
        N*=19;
        for(int h=0;h<=1;h++){
            vector<unsigned char> seen(N);int cycles=0,survivors=0;
            for(int i=1;i<N;i++)if(i%19&&!seen[i]){
                vector<int> path;int j=i;
                while(!seen[j]){seen[j]=1;path.push_back(j);j=step(j,k,h).next;}
                if(seen[j]==1){
                    auto p=find(path.begin(),path.end(),j);assert(p!=path.end());
                    vector<int> cyc(p,path.end());cycles++;
                    End st=stable(cyc,k,h);
                    if(st.any()){
                        survivors++;
                        assert(k==1&&h==0&&cyc.size()==3);
                        rotate(cyc.begin(),find(cyc.begin(),cyc.end(),3),cyc.end());
                        assert((cyc==vector<int>{3,6,12}));
                        st=stable(cyc,k,h);End want;want.set(20);want.set(29);
                        assert(st==want);exceptions++;
                    }
                }
                for(int s:path)seen[s]=2;
            }
            assert(cycles==expected[h][k-1]);
            cout<<"k="<<k<<" h="<<h<<" cycles="<<cycles<<" endpoint survivors="<<survivors<<'\n';
        }
    }
    assert(exceptions==1);
    cout<<"PASS: only the explicitly excluded two-column exception survives the endpoint test.\n";
}
