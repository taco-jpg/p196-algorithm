// Heterogeneous sign-stock exact first-overlap receipt.
// The note gives all-k digit patterns and normalization inequalities.
const A=(x,m)=>{if(!x)throw Error(JSON.stringify(m))};
const R=(n,p=String(n).length)=>BigInt(String(n).padStart(p,'0').split('').reverse().join(''));
const T=n=>n+R(n);
const B=(n,p)=>10n**BigInt(p)-R(n-1n,p);
let rows=[];
for(let k=2;k<=12;k++){
 let Y=10n**BigInt(k-1),X=10n*Y,p=2*k,P=X*X,M=(5n*X*X-X+5n)/9n,C=M/5n,S=1n-P+P*P+P**3n;
 A(String(M-1n)==='5'.repeat(k)+'4'.repeat(k)&&B(M,p)===M,'M anti');
 A(String(C)==='1'.repeat(k)+'0'+'8'.repeat(k-2)+'9','C digits');
 A(R(C,p)===(890n*Y*Y-790n*Y-1n)/9n&&B(C,p)===(100n*Y*Y+790n*Y+1n)/9n,'C reversals');
 let n0=2n*M*S,aa=210n*Y*Y-90n*Y+1n,bb=(1100n*Y*Y+770n*Y+11n)/9n,n1=T(n0);
 A(n1===aa-bb*P+bb*P*P+aa*P**3n,'actual first contact');
 let a=10n*Y*Y-90n*Y+1n,u=(200n*Y*Y+770n*Y-7n)/9n;
 A(n1===2n*P**4n+(a+1n)*P**3n+u*P*P+(P-u)*P+a,'baseP first contact');
 A(String(a).padStart(p,'0')==='0'+'9'.repeat(k-2)+'1'+'0'.repeat(k-1)+'1','a digits');
 A(String(u)==='2'.repeat(k-2)+'30'+'7'.repeat(k),'u digits');
 let r=R(a,p),t=R(u,p),s=R(a+1n,p),tm=R(u-1n,p);
 A(r===10n*Y*Y+2n*Y-10n&&s===r+P/10n,'a rev');
 A(t===(7000n*Y*Y-671n*Y-20n)/90n&&tm===t-P/10n,'u rev');
 let raw=[a+2n+10n*s,P-u+10n*t,u+10n*(P-1n-tm),a+1n+10n*r],carry=0n,ks=[],digits=[];
 for(let x of raw){let y=x+carry;carry=y/P;ks.push(Number(carry));digits.push(y%P)}
 A(ks.join(',')==='2,8,3,1','true normalization');
 let ap=10n*Y*Y-70n*Y-97n,up=(400n*Y*Y+1441n*Y-5n)/9n,n2=T(n1);
 A(n2===3n*P**4n+(ap+2n)*P**3n+up*P*P+(P-up)*P+ap,'actual preserved complement');
 A(String(up)==='4'.repeat(k-2)+'604'+'5'.repeat(k-1),'up digits');
 A(up+10n*R(up,p)+5n===6n*P+11n*Y,'exact palindrome obstruction');
 A([n0,n1,n2].every(x=>x!==R(x)),'all three literal safe');
 rows.push({k,width:String(n2).length,carry:ks});
}
console.log(JSON.stringify({status:'PASS',rows,scope:'first contact and one complement-preserving step, k>=2, no renewal'}));
