"use strict";
function analyseA0(){
 const nm=new Map(),gm=new Map();
 function ng(w,l=0,h=0){const k=w.join(",")+"|"+l+"|"+h;if(nm.has(k))return nm.get(k);if(w.length===0)return[[]];const out=[];for(let a=0;a<19;a++)for(let z=0;z<2;z++)if(Math.floor((a+z)/10)===h&&w[0]===(a+l)%10+(a+z)%10)for(const t of ng(w.slice(1),Math.floor((a+l)/10),z))out.push([a,...t]);nm.set(k,out);return out;}
 function gt(w,prev,l,h){const k=w.join(",")+"|"+prev+"|"+l+"|"+h;if(gm.has(k))return gm.get(k);if(w.length===0)return[0,1].some(z=>Math.floor((prev+z)/10)===h)?[[]]:[];const out=[];for(let a=0;a<19;a++)for(let z=0;z<2;z++)if(Math.floor((prev+z)/10)===h&&w[0]===(a+l)%10+(prev+z)%10)for(const t of gt(w.slice(1),a,Math.floor((a+l)/10),z))out.push([a,...t]);gm.set(k,out);return out;}
 function g(w){if(!w.length||w[0]===0||w[0]>10)return[];const a=w[0]<=9?w[0]+9:9;return gt(w.slice(1),a,Math.floor(a/10),1).map(t=>[a,...t]);}
 const four=[],initial=[16,4,14,9];let frontier=[initial];
 for(let depth=0;depth<5;depth++){const rows=frontier.map(w=>({word:w,ng:ng(w),g:g(w)}));four.push({depth,rows});frontier=Array.from(new Map(rows.flatMap(x=>[...x.ng,...x.g]).map(w=>[w.join(","),w])).values());if(frontier.length>500)break;}
 const fifth=[];for(let t=0;t<10;t++){for(const f of ng([...initial,t]))for(const e of ng(f))for(const h of ng(e))fifth.push({t,f,e,h,nextN:ng(h),nextG:g(h)});}
 return{schema:"p196-a0-164149-exact-prefix-investigation-v1",status:"COMPUTATIONAL_EVIDENCE_ONLY",four,fifth,native_calls:0,qualification:"Finite necessary inverse prefixes. Actual reachability, admissible centers, and all-time exclusion are not inferred."};
}
module.exports=analyseA0;
