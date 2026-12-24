const fs = require("node:fs");
const path = require("node:path");
const P = JSON.parse(fs.readFileSync(path.join(__dirname, "../494839-w20-charge/ports.json"), "utf8"));
const inverse = (t,dst,pref)=>{
 const p=P[t],target=p.m?[p.target,...dst]:dst;
 let st=[{l:p.L,ho:p.H,e:p.p,q:[]}];
 for(let j=0;j<target.length;j++){
  const next=[];
  for(const s of st)for(let q=0;q<=18;q++){if(j<pref.length&&q!==pref[j])continue;const d=(q+s.l)%10,lo=Math.floor((q+s.l)/10);
    for(let h=0;h<=1;h++){const e=(q+h)%10,ho=Math.floor((q+h)/10);if(ho!==s.ho||d+(p.g?s.e:e)!==target[j])continue;next.push({l:lo,ho:h,e,q:[...s.q,q]});}
  }
  st=next;
 }
 return st.map(s=>({src:s.q,inward:s.ho,lowExit:s.l}));
};
const prefix = {"45":[9,7,1],"46":[9,15,3],"47":[13,5,9],"48":[7,12,9],"49":[10,3,9],"50":[0,8,9],"51":[6,8,17],"52":[13,17,15],"53":[12,14,10]};
let states=[{rows:{53:prefix[53]},edges:{}}];
const levels={};
for(let t=52;t>=47;t--){const next=[];for(const s of states)for(const v of inverse(t,s.rows[t+1],prefix[t]))next.push({rows:{...s.rows,[t]:v.src},edges:{...s.edges,[t]:v.inward}});states=next;levels[t]=states;}
process.stdout.write(JSON.stringify({status:"COMPUTATIONAL_LOCAL_PREFIX_CONTROL",levels},null,2)+"\n");
