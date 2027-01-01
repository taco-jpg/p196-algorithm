"use strict";
const assert=require("node:assert/strict");
const rev=n=>BigInt(n.toString().split("").reverse().join(""));
function primary(P){
 const q=100n*P,D=[11n*P-1n,11n*P+98n,22n*P+87n,44n*P+65n,88n*P+21n,176n*P-67n];
 return [150n*P*P-55n*P+4n,550n*P*P+495n*P-55n,...D.map(d=>(d+1n)*(q-1n))];
}
function alternate(P){return [11500n*P*P-5115n*P+50n,16500n*P*P+53735n*P-539n,33000n*P*P-2530n*P+22n,...primary(10n*P).slice(1)]}
function verify(row){for(let t=0;t<row.length;t++){assert.notEqual(row[t],rev(row[t]));if(t+1<row.length)assert.equal(row[t]+rev(row[t]),row[t+1])}}
let c=0,a=0;for(let m=3;m<=50;m++){let P=10n**BigInt(m);let T=primary(P);verify(T);c+=T.length-1;assert.equal(T.at(-1),(176n*P-66n)*(100n*P-1n));if(m>=5){let U=alternate(P);verify(U);a+=U.length-1;assert.equal(U[3],primary(10n*P)[1]);assert.equal(U.at(-1),primary(10n*P).at(-1));}}
console.log("PASS",c,"primary actual clocks,",a,"alternate actual clocks");
