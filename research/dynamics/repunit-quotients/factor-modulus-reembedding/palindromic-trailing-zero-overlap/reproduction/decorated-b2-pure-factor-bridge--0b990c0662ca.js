'use strict';
const rev=n=>BigInt([...String(n)].reverse().join('')), f=n=>n+rev(n), safe=n=>n>0n&&n!==rev(n);
let cases=0,clocks=0,cols=0;
for(let a=4;a<=250;a++){
 const H=10n**BigInt(a),M=H-1n,D=100n*H-91n,Y=191n*H-92n,Z=1001n*M,W=11000n*M,T=1000n*M,J=819n*M,E=91n*M/9n,S=910n*M,K=9999n*M;
 const states=[D,Y,Z,W,T,J,S,K];if(!states.every(safe))throw Error('safety '+a);
 if(String(D)!=='9'.repeat(a)+'09'||String(Y)!=='190'+'9'.repeat(a-2)+'08'||String(J)!=='818'+'9'.repeat(a-3)+'181'||String(Z)!=='1000'+'9'.repeat(a-4)+'8999'||E!==rev(E))throw Error('word '+a);
 if(rev(D)!==91n*H-1n||rev(Y)!==810n*H-909n||rev(J)!==182n*M||rev(Z)!==9999n*M||rev(K)!==1001n*M)throw Error('reverse '+a);
 const pairs=[[D,Y],[Y,Z],[Z,W],[T,Z],[J,Z],[S,Z],[K,W]];
 for(const [n,m] of pairs){if(f(n)!==m)throw Error('literal '+a);cols+=String(n).length;clocks++;}
 if(String(D).length!==a+2||String(K).length!==a+4||String(Y).length!==a+3||String(Z).length!==a+4||String(W).length!==a+5)throw Error('width '+a);
 cases++;
}
console.log('PASS',cases,clocks,cols);