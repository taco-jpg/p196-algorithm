'use strict';
const assert=require('node:assert/strict');
function num(s,b){let n=0n;for(let c of s)n=n*BigInt(b)+BigInt(c);return n}
function words(k){let u='3'.repeat(k),v='3'.repeat(k-1),z='0'.repeat(k+1),a='0'.repeat(k-1);
 return ['10'+u+'23'+z,'11'+a+'312'+v+'01','22'+a+'131'+v+'12','10'+u+'3'+'23'+z,'11'+a+'3222'+v+'01','22'+a+'2111'+v+'12','10'+u+'3'+'23'+z+'0']}
function carry(s){let d=[...s].reverse().map(Number),c=[0],o=[];for(let i=0;i<d.length;i++){let r=d[i]+d.at(-1-i)+c[i];c.push(Math.floor(r/4));o.push(r%4)}if(c.at(-1))o.push(c.at(-1));return {c,out:o.reverse().join(''),d}}
let cases=0;
for(let k=1;k<=32;k++){
 let ss=words(k),X=4n**BigInt(k),values=[320n*X*X-20n*X,320n*X*X+220n*X-15n,640n*X*X+120n*X-10n,1280n*X*X-20n*X,1280n*X*X+940n*X-15n,2560n*X*X+600n*X-10n,5120n*X*X-80n*X];
 for(let t=0;t<7;t++){assert.equal(num(ss[t],4),values[t]);assert.notEqual(ss[t],ss[t].split('').reverse().join(''));if(t<6){let {out,c,d}=carry(ss[t]);assert.equal(out,ss[t+1]);assert.equal(num(out,4),num(ss[t],4)+num(ss[t].split('').reverse().join(''),4));if(t<3){let L=d.length,s=[d[1],d[L-2],c[1],c[2],c[L-2],c[L-1]],expected=[[0,0,0,0,1,0],[0,1,0,0,1,0],[1,2,1,1,0,0]][t];assert.deepEqual(s,expected)}}}
 cases++;
}
// Binary and quaternary exact expanded debt alphabet.
for(let [b,A,B,alpha,beta] of [[2,5,4,-1,0],[4,3,2,-1,1]])for(let a=0;a<b;a++)for(let z=0;z<b;z++)for(let e=-5;e<=5;e++)for(let f=-5;f<=5;f++)if(A*a+B*e>=0&&A*a+B*e<=9&&A*z+B*f>=0&&A*z+B*f<=9)for(let c=0;c<=1;c++){let q=a+z+c,co=Math.floor(q/b),a1=q%b,e1=e+f+alpha*c+beta*co,out=A*a1+B*e1;if(out>=0&&out<=9){let raw=A*a+B*e+A*z+B*f+c;assert.equal(Math.floor(raw/10),co);assert.equal(raw%10,out)}}
console.log(JSON.stringify({cases,scope:'base4 literal theorem samples and exact second-column carry bits; algebraic obstruction all k in README, specified same-carry codes only'}));
