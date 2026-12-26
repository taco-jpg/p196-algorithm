// Independent fixed-certificate verifier. No graph, census, Lean or controller execution.
// readBlob(sha) supplies immutable UTF-8 source/metadata only.
async function verifyThirdControl(readBlob) {
 const bytes=s=>Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0));
 function sha1(s){const a=bytes(s),n=a.length*8; a.push(128);while(a.length%64!==56)a.push(0);for(const v of [Math.floor(n/4294967296),n>>>0])for(let i=3;i>=0;i--)a.push(v>>>(i*8)&255);let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const R=(v,n)=>v<<n|v>>>(32-n);for(let p=0;p<a.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=a[p+4*i]<<24|a[p+4*i+1]<<16|a[p+4*i+2]<<8|a[p+4*i+3];for(let i=16;i<80;i++)w[i]=R(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let [A,B,C,D,E]=H;for(let i=0;i<80;i++){const f=i<20?(B&C)|(~B&D):i<40?B^C^D:i<60?(B&C)|(B&D)|(C&D):B^C^D,k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,z=(R(A,5)+f+E+k+w[i])|0;E=D;D=C;C=R(B,30);B=A;A=z;}H=H.map((v,i)=>(v+[A,B,C,D,E][i])|0);}return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}

 const git=s=>sha1("blob "+bytes(s).length+"\0"+s);


const pins={
  "source": "5fd7ffc338720d81cb06236ba2758284e04867f1",
  "index": "034c649288478580070c85dd74dff1ccc227d951",
  "type": "12a8da6aae6e4570f5034e510d14688b070c9548",
  "api": "90cd96d382224b96740e7b45b1299cecbc634c8c",
  "audit": "22af34013562a044312e7653e1d5e87187449dc0",
  "ordered": "b2e538615ba27d1141180a92a9cf6fac2a68ef56",
  "inverse": "7ab5af869335e13f04f66b079bf1c1e7bb554d35",
  "template": "c89b58670c4dffde1eb8fb9db0cd2d60e7ccd671",
  "foundation": "8a865176625283648a8a20dd2411ed77670eb0a2",
  "data": "09e6644ef7f596acd4df1aa35dc2dd2c603c513f",
  "generator": "ca8b7b84f621cdbdb74b81db383f1f119a1d3512",
  "scopeDelta": "48c8c9ae3d5efec3be10f73dc9e199a209724203"
};
const raw={},checks=[];async function rd(n){raw[n]=await readBlob(pins[n]);if(typeof raw[n]!=="string"||git(raw[n])!==pins[n])throw new Error("Pinned input differs "+n);return raw[n];}
for(const n of Object.keys(pins))await rd(n);
const s=raw.source,type=raw.type.trimEnd(),api=JSON.parse(raw.api),ordered=JSON.parse(raw.ordered),inv=JSON.parse(raw.inverse),data=JSON.parse(raw.data),index=JSON.parse(raw.index),scope=JSON.parse(raw.scopeDelta);
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function check(name,pass,evidence){checks.push({name,pass:!!pass,evidence});if(!pass)throw new Error(name);}
function block(name){const re=new RegExp("^def "+name+"\\b","m"),m=s.match(re);if(!m)throw new Error(name);const tail=s.slice(m.index),end=tail.slice(1).search(/\n(?:private )?(?:def|theorem)\s/);return end<0?tail:tail.slice(0,end+1);}
function table(name){const a=[];for(const m of block(name).matchAll(/\|\s+(\d+)\s*=>\s*\(#\[([^\]]*)\]/g))a[+m[1]]=m[2].split(",").map(x=>Number(x.trim()));return a;}
function vector(name){return block(name).match(/#\[([^\]]*)\]/)[1].split(",").map(x=>Number(x.trim()));}
const rows=table("controlRow"),digits=table("controlDigit"),widths=vector("controlWidth"),clocks=vector("controlClock"),nums=[];
for(const m of block("controlNumber").matchAll(/\|\s+(\d+)\s*=>\s*(\d+)/g))nums[+m[1]]=BigInt(m[2]);
const value=a=>a.reduceRight((n,x)=>n*10n+BigInt(x),0n),reverse=n=>BigInt(n.toString().split("").reverse().join("")),step=n=>n+reverse(n),pal=n=>n===reverse(n);
function phys(q,L=q.length){if(L!==q.length)throw new Error("Width mismatch");const c=[0],o=[];for(let i=0;i<L;i++){o.push((q[i]+c[i])%10);c.push(Math.floor((q[i]+c[i])/10));}const ex=c[L]===0?o:[...o,c[L]];return{c,w:ex.length,output:ex,q:ex.map((x,i)=>x+ex[ex.length-1-i])};}
const admissible=(q,L)=>q.length===L&&L>0&&q[0]>0&&q.every((x,i)=>x<=18&&x>=0&&x===q[L-1-i]&&(i!==L-1-i||x%2===0));
const ph=rows.map(q=>phys(q)),trace=[nums[0]];for(let i=0;i<14;i++)trace.push(step(trace.at(-1)));
function splitTop(x,sep){let dep=0,last=0;const ans=[];for(let i=0;i<x.length;i++){const c=x[i];if("([{⟨".includes(c))dep++;else if(")]}⟩".includes(c))dep--;else if(dep===0&&x.startsWith(sep,i)){ans.push(x.slice(last,i).trim());last=i+sep.length;i+=sep.length-1;}}ans.push(x.slice(last).trim());if(dep!==0)throw new Error("Unbalanced field/constructor");return ans;}
const begin=type.indexOf("(∀ t, t < 14 → Canonical"),fields=splitTop(type.slice(begin),"∧"),pm=s.lastIndexOf("  exact ⟨canonical_rows,"),proof=s.slice(pm+"  exact ⟨".length,s.indexOf("\n#print axioms",pm)).trim().replace(/⟩$/,""),proofs=splitTop(proof,",");
check("All pinned source/metadata inputs exact",Object.keys(raw).length===12,Object.entries(pins));
check("Sole exact accepted Foundation import",eq([...s.matchAll(/^import\s+([^\n]+)/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums"]),pins.foundation);
check("Closed0 complete136 API",type.startsWith("theorem third_growth_residual_history_control :")&&fields.length===136&&api.endpoints[0].explicit_arguments===0&&api.endpoints[0].public_fields===136,{fields:fields.length,arguments:0});
check("Source/API complete header binding",api.endpoints[0].full_type===type&&s.split(type+" := by").length-1===1,pins.api);
const example=type.replace(/^theorem\s+\S+/,"example");
check("Full imported example binding",raw.audit.split(example+" := by").length-1===1&&[...raw.audit.matchAll(/^example\b/gm)].length===1,pins.audit);
check("One public axiom audit",eq([...s.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]),["third_growth_residual_history_control"]),1);
const withoutComments=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
check("No holes/custom axioms/native tactic/command adapter",!/^\s*(?:axiom|unsafe|opaque|elab|macro|variable)\b/m.test(withoutComments)&&!/(?:\bsorry\b|\badmit\b|\bnative_decide\b)/.test(withoutComments),true);
let cur=raw.template;const stageChecks=[];for(const st of inv.stages){if(cur.slice(st.position,st.position+st.before.length)!==st.before)throw new Error("Inverse forward "+st.order);const before=git(cur);cur=cur.slice(0,st.position)+st.after+cur.slice(st.position+st.before.length);stageChecks.push({order:st.order,before,after:git(cur)});}
check("Five whole-source forward stages exact",inv.stages.length===5&&cur===s,stageChecks);
for(const st of inv.stages.slice().reverse()){if(cur.slice(st.position,st.position+st.after.length)!==st.after)throw new Error("Inverse reverse "+st.order);cur=cur.slice(0,st.position)+st.before+cur.slice(st.position+st.after.length);}
check("Whole inverse recovers exact template",cur===raw.template,pins.template);
const ancillaryNames={fullType:"type",api:"api",audit:"audit",fields:"ordered"};
check("All four ancillary creations exact",inv.ancillary_creations.length===4&&inv.ancillary_creations.every(x=>x.before===""&&git(x.after)===x.sha&&x.after===raw[ancillaryNames[x.name]]),inv.ancillary_creations.map(x=>({name:x.name,sha:x.sha})));
check("Scope clarification changes only the stated comment",s.split(scope.newText).length-1===1&&git(s.replace(scope.newText,scope.oldText))===scope.sourceBefore&&git(raw.generator.replace(scope.newText,scope.oldText))===scope.generatorBefore,scope);
check("Fourteen fixed literal tables and numerals",rows.length===14&&digits.length===14&&widths.length===14&&clocks.length===14&&nums.length===14,{widths,clocks});
check("Saved finite data numerical identities",eq(data.numbers,nums.map(String))&&eq(data.allWidths,widths)&&eq(data.allClocks,clocks),pins.data);
check("Every canonical decimal digit and leading digit",digits.every((q,t)=>q.length===widths[t]&&q.every(x=>0<=x&&x<=9)&&q.at(-1)>0),14);
check("All fourteen canonical digit values",digits.every((q,t)=>value(q)===nums[t]),nums.map(String));
check("All675 represented paired cells",rows.every((q,t)=>q.length===widths[t]&&q.every((x,i)=>x===digits[t][i]+digits[t][widths[t]-1-i])),rows.reduce((n,q)=>n+q.length,0));
check("All fourteen admissibility conjunctions",rows.every((q,t)=>admissible(q,widths[t])),14);
check("All fourteen exact clocks",ph.every((q,t)=>q.c.at(-1)===clocks[t]),clocks);
check("All thirteen full next-width and paired joins",ph.slice(0,13).every((q,t)=>q.w===widths[t+1]&&eq(q.q,rows[t+1])),widths.slice(1).reduce((a,b)=>a+b,0));
check("All thirteen complete output-digit joins",ph.slice(0,13).every((q,t)=>eq(q.output,digits[t+1])),13);
check("All thirteen numeric reverse-add edges",nums.slice(0,13).every((n,t)=>step(n)===nums[t+1]),13);
check("Every paired-column value equals the next numeric step",rows.every((q,t)=>value(q)===step(nums[t])),14);
check("All fourteen canonical numbers divisible11/non3",nums.every(n=>n%11n===0n&&n%3n!==0n),nums.map(n=>({mod11:String(n%11n),mod3:String(n%3n)})));
check("All fourteen paired values divisible11/non3",rows.every(q=>value(q)%11n===0n&&value(q)%3n!==0n),14);
check("Local orbit0 through13 equals every fixed numeral",nums.every((n,t)=>trace[t]===n),14);
check("No local palindrome at any time0 through13",trace.slice(0,14).every(n=>!pal(n)),trace.slice(0,14).map(pal));
check("First palindrome is exactly localtime14",trace.findIndex(pal)===14&&trace[14].toString()===index.first_palindrome&&index.first_palindrome_time===14,{time:14,number:trace[14].toString()});
check("Ordered136 statements and proof terms exact",proofs.length===136&&ordered.fields.length===136&&fields.every((f,i)=>f===ordered.fields[i].statement&&proofs[i]===ordered.fields[i].proof),136);
const aliases={u:rows[0],t:rows[1],s:rows[2],r:rows[3],q:rows[4],a:rows[5],b:rows[6],p:rows[7]};
for(const[name,prior]of[["T","p"],["g","T"],["e","g"],["h","e"],["k","h"],["m","k"]])aliases[name]=phys(aliases[prior]).q;
const fieldResults=[];
for(let i=0;i<fields.length;i++){
 const f=fields[i],n=f.replace(/\s+/g," ").trim();let pass,kind,m;
 if(i===0){kind="canonical";pass=digits.every((q,t)=>q.length===widths[t]&&q.every(x=>0<=x&&x<=9)&&q.at(-1)>0&&value(q)===nums[t]);}
 else if(i===1){kind="columnSum";pass=rows.every((q,t)=>q.every((x,j)=>x===digits[t][j]+digits[t][widths[t]-1-j]));}
 else if(i===2){kind="admissible";pass=rows.every((q,t)=>admissible(q,widths[t]));}
 else if(i===3){kind="full physical joins";pass=ph.slice(0,13).every((q,t)=>q.c.at(-1)===clocks[t]&&q.w===widths[t+1]&&eq(q.q,rows[t+1]));}
 else if(i===4){kind="numeric steps";pass=nums.slice(0,13).every((n,t)=>step(n)===nums[t+1]);}
 else if(i===5){kind="local orbit";pass=nums.every((n,t)=>trace[t]===n);}
 else if(i===6){kind="number moduli";pass=nums.every(n=>n%11n===0n&&n%3n!==0n);}
 else if(i===7){kind="row value moduli";pass=rows.every(q=>value(q)%11n===0n&&value(q)%3n!==0n);}
 else if(i===8){kind="value steps";pass=rows.slice(0,13).every((q,t)=>value(q)===nums[t+1]);}
 else if(i===9){kind="literal nonpalindromes";pass=nums.every(n=>!pal(n));}
 else if(i===10){kind="final step palindrome";pass=pal(step(nums[13]));}
 else if(i===11){kind="local prior nonpalindromes";pass=trace.slice(0,14).every(n=>!pal(n));}
 else if(i===12){kind="local final palindrome";pass=pal(trace[14]);}
 else if(i>=13&&i<=15){kind="literal sequence";const list=n.match(/=\s*\[([^\]]+)\]/);if(!list)throw new Error("Sequence field");const vals=list[1].split(",").map(x=>x.trim());pass=eq(vals,i===13?widths.map(String):i===14?clocks.map(String):nums.map(String));}
 else if(i===16){kind="seed";m=n.match(/^controlNumber 0 = (\d+)$/);pass=!!m&&nums[0]===BigInt(m[1]);}
 else if((m=n.match(/^carry ([A-Za-z]) (\d+) = (\d+)$/))){kind="carry";pass=phys(aliases[m[1]]).c[+m[2]]===+m[3];}
 else if((m=n.match(/^nextWidth ([A-Za-z]) (\d+) = (\d+)$/))){kind="width";pass=phys(aliases[m[1]],+m[2]).w===+m[3];}
 else if((m=n.match(/^([A-Za-z]) (\d+) = (\d+)$/))){kind="coefficient";pass=aliases[m[1]][+m[2]]===+m[3];}
 else if((m=n.match(/^\(∀ i, i < (\d+) → nextColumns ([A-Za-z]) (\d+) i = ([A-Za-z]) i\)$/))){kind="full actual join";const q=phys(aliases[m[2]],+m[3]).q,r=aliases[m[4]];pass=q.length===+m[1]&&r.length===+m[1]&&eq(q,r);}
 else if((m=n.match(/^\(∀ i, (\d+) ≤ i → i < (\d+) → ([A-Za-z]) i = (\d+)\)$/))){kind="finite collar";const q=aliases[m[3]];pass=+m[2]<=q.length&&q.slice(+m[1],+m[2]).every(x=>x===+m[4]);}
 else if((m=n.match(/^\(∀ i, i < (\d+) → ([A-Za-z]) i ≤ (\d+)\)$/))){kind="full low bound";const q=aliases[m[2]];pass=q.length===+m[1]&&q.every(x=>x<=+m[3]);}
 else if((m=n.match(/^\(∀ i, i < (\d+) → ([A-Za-z]) i = controlRow (\d+) i\)$/))){kind="actual/literal finite identity";const q=aliases[m[2]],r=rows[+m[3]];pass=q.length===+m[1]&&r.length===+m[1]&&eq(q,r);}
 else if((m=n.match(/^\((\d+) : Nat\) (≤|=) ([\d*+]+)$/))){kind="geometry";const right=m[3].split("+").reduce((a,t)=>a+t.split("*").reduce((x,y)=>x*Number(y),1),0);pass=m[2]==="="?+m[1]===right:+m[1]<=right;}
 else if(i===135){kind="complete F8 predicate";const X=phys(aliases.T,48).w,E=phys(aliases.g,X).q,N=phys(aliases.g,X).w,E1=phys(E,N).q,E2=phys(E1,N).q,E3=phys(E2,N).q;pass=X===49&&N===50&&phys(E,N).c[N]===0&&phys(E1,N).c[N]===0&&phys(E2,N).c[N]===0&&E3.length===N&&E3.every(x=>x<=9)&&E[18]===8&&E[19]===9&&E.slice(19,24).every(x=>x===9)&&E[24]===10;}
 else throw new Error("Unhandled exact field "+(i+1)+": "+n);
 fieldResults.push({index:i+1,statement:f,proof:proofs[i],kind,pass:!!pass});
}
check("Every one of136 public conjuncts directly true",fieldResults.every(x=>x.pass),136);
check("Actual rather than parallel later-row definitions",eq(aliases.T,rows[8])&&eq(aliases.g,rows[9])&&eq(aliases.e,rows[10])&&eq(aliases.h,rows[11])&&eq(aliases.k,rows[12])&&eq(aliases.m,rows[13]),["T","g","e","h","k","m"]);
check("Exact F8 geometry and residual110 collar",48===2*24&&24===17+7&&48===2*17+14&&eq(aliases.T.slice(17,24),[4,17,16,5,9,13,2])&&aliases.T.slice(3,17).every(x=>x===9),{j:17,v:24,pWidth:48});
function decl(name,text){const re=new RegExp("^(?:private )?theorem "+name+"\\b","m"),m=text.match(re);if(!m)throw new Error("Theorem missing "+name);const end=text.indexOf("\n\n",m.index);return text.slice(m.index,end<0?text.length:end);}
check("Three finite-prefix congruence helpers retain template proof bytes",["finite_edge","add_pair_congr","transfer_edge"].every(n=>decl(n,s)===decl(n,raw.template)),["finite_edge","add_pair_congr","transfer_edge"]);
const checked=[...s.matchAll(/^private theorem (checked_\w+)\b/gm)].map(m=>m[1]);
check("All sixteen closed certificates use ordinary decide",checked.length===16&&checked.every(n=>/:= by\s+decide\s*$/.test(decl(n,s))),checked);
check("Exact accepted numeric bridge signature is present",raw.foundation.includes("theorem step_eq_word_value (n : Nat) (d q : Nat → Nat) (L : Nat)")&&decl("numeric_steps",s).includes("(step_eq_word_value (controlNumber t) (controlDigit t)\n    (controlRow t) (controlWidth t)"),"FoldedDecimal.step_eq_word_value");
check("Canonical/admissible transport binds accepted Foundation APIs",raw.foundation.includes("theorem canonical_admissible (n : Nat) (d : Nat → Nat) (L : Nat)")&&raw.foundation.includes("theorem admissible_congr (L : Nat) (q r : Nat → Nat) (ha : Admissible L q)")&&decl("admissible_rows",s).includes("NormalizationBridge.admissible_congr")&&decl("admissible_rows",s).includes("NormalizationBridge.canonical_admissible"),["canonical_admissible","admissible_congr"]);
check("First-palindrome proof uses internally derived local orbit",s.includes("rw [numeric_reached t ht]\n    exact hnotpal t ht")&&s.includes("change Palindrome (step (orbit (controlNumber 0) 13))\n    rw [numeric_reached 13 (by decide)]\n    exact checked_final_palindrome"),"No new membership or age premise");
check("Scope asserts neither actual196 membership nor nonmembership",api.actual196_membership_claimed===false&&api.actual196_nonmembership_proved===false&&index.actual196_membership_claimed===false&&index.actual196_nonmembership_proved===false&&!/\borbit\s+196\b/.test(withoutComments)&&s.includes(scope.newText),true);
return {schema:"p196-third-growth-control-independent-static-numeric-peer-v1",status:"PASS_SOURCE_API_FIXED_ARITHMETIC_NATIVE_PENDING",checks,pass:checks.length,fail:0,full_field_evaluations:fieldResults,exact_numbers:nums.map(String),local_trace_through14:trace.map(String),first_palindrome:{time:14,value:trace[14].toString(),prior_times_all_nonpalindromic:true},widths,clocks,rows,digits,carries:ph.map(x=>x.c),paired_values:rows.map(x=>value(x).toString()),canonical_mod11:nums.map(x=>String(x%11n)),canonical_mod3:nums.map(x=>String(x%3n)),canonical_mod9:nums.map(x=>String(x%9n)),row_mod11:rows.map(q=>String(value(q)%11n)),row_mod3:rows.map(q=>String(value(q)%3n)),paired_cells:675,finite_join_cells:629,source_pins:pins,actions:{graph_or_census:0,Lean_or_Lake:0,accepted_proof_execution:0,provider_or_payload:0,refs:0},actual196_membership_claimed:false,actual196_nonmembership_proved:false};
}
