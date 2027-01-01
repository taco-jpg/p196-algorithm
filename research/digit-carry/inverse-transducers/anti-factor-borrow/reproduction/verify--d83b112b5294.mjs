import { readFileSync } from 'node:fs';
import assert from 'node:assert/strict';
const packet=JSON.parse(readFileSync(new URL('./packet.json',import.meta.url),'utf8'));
const a=eval(packet.verifier), b=eval(packet.denom11Source);
assert.deepStrictEqual(a,packet.receipt);assert.deepStrictEqual(b,packet.denom11);
const c=(()=>{
const rev=x=>BigInt(String(x).split('').reverse().join(''))
let gates=[],tests=0
for(let m=3;m<=6;m++){let Q=10n**BigInt(m)
for(let h=1;h<=200000;h++){let H=BigInt(h),D=10n**BigInt(String(H).length),T=D+H-rev(H);tests++;if((T+1n)%(Q+1n))continue;let r=(T+1n)/(Q+1n),d=String(r).length
if(r<2n||m<=d+1)continue
let growth=String(T).length>String(H).length
if(growth)throw Error('growth gate')
let R=r-1n,p=String(R).padStart(d,'0'),anti=R+BigInt(p.split('').reverse().join(''))===10n**BigInt(d)-1n
if(!anti)throw Error('not anti')
gates.push({m,H:h,r:String(r),T:String(T)})}}
return {tests,gates:gates.slice(0,20),n:gates.length}
})();
assert.deepStrictEqual(c,{"tests":800000,"gates":[{"m":4,"H":100019,"r":"19","T":"190018"},{"m":4,"H":100028,"r":"28","T":"280027"},{"m":4,"H":100037,"r":"37","T":"370036"},{"m":4,"H":100046,"r":"46","T":"460045"},{"m":4,"H":100055,"r":"55","T":"550054"},{"m":4,"H":100064,"r":"64","T":"640063"},{"m":4,"H":100073,"r":"73","T":"730072"},{"m":4,"H":100082,"r":"82","T":"820081"},{"m":4,"H":100091,"r":"91","T":"910090"},{"m":4,"H":101119,"r":"19","T":"190018"},{"m":4,"H":101128,"r":"28","T":"280027"},{"m":4,"H":101137,"r":"37","T":"370036"},{"m":4,"H":101146,"r":"46","T":"460045"},{"m":4,"H":101155,"r":"55","T":"550054"},{"m":4,"H":101164,"r":"64","T":"640063"},{"m":4,"H":101173,"r":"73","T":"730072"},{"m":4,"H":101182,"r":"82","T":"820081"},{"m":4,"H":101191,"r":"91","T":"910090"},{"m":4,"H":102219,"r":"19","T":"190018"},{"m":4,"H":102228,"r":"28","T":"280027"}],"n":450});
console.log(JSON.stringify({borrow:a,denom11:b,separated:c},null,2));
