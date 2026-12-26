(function(input){

function utf8(s) {
  const b=[];for(const c of s){const n=c.codePointAt(0);if(n<128)b.push(n);
  else if(n<2048)b.push(192|(n>>6),128|(n&63));
  else if(n<65536)b.push(224|(n>>12),128|((n>>6)&63),128|(n&63));
  else b.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return b;
}
function sha1Bytes(bytes) {
  const a=bytes.slice(), bit=bytes.length*8; a.push(128);while(a.length%64!==56)a.push(0);
  const high=Math.floor(bit/4294967296),low=bit>>>0;
  for(let k=3;k>=0;k--)a.push((high>>>(k*8))&255);
  for(let k=3;k>=0;k--)a.push((low>>>(k*8))&255);
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const rol=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let off=0;off<a.length;off+=64){
    const w=new Array(80);for(let t=0;t<16;t++)w[t]=(a[off+t*4]<<24)|(a[off+t*4+1]<<16)|(a[off+t*4+2]<<8)|a[off+t*4+3];
    for(let t=16;t<80;t++)w[t]=rol(w[t-3]^w[t-8]^w[t-14]^w[t-16],1);
    let A=h0,B=h1,C=h2,D=h3,E=h4;
    for(let t=0;t<80;t++){let f,k;if(t<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(t<40){f=B^C^D;k=0x6ed9eba1;}else if(t<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}
      const x=(rol(A,5)+f+E+k+w[t])|0;E=D;D=C;C=rol(B,30);B=A;A=x;}
    h0=(h0+A)|0;h1=(h1+B)|0;h2=(h2+C)|0;h3=(h3+D)|0;h4=(h4+E)|0;
  }return [h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
function gitBlob(s) {const b=utf8(s);return sha1Bytes([...utf8("blob "+b.length+"\0"),...b]);}

const checks=[];
function check(name,ok,detail=null){if(!ok)throw Error(name);checks.push({name,pass:true,detail});}
function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function decl(s,n){const m=new RegExp("^(?:private )?(?:theorem|def) "+n+"\\b","m").exec(s);if(!m)throw Error("missing "+n);const r=s.slice(m.index),e=/\n(?:private theorem|theorem|def|#print|end)\b/.exec(r);return r.slice(0,e?e.index:r.length).replace(/\n\/--[\s\S]*$/,"").trimEnd();}
function verify(j){let count=0;for(const f of j.files){if(gitBlob(f.before)!==f.baseline_git_blob||gitBlob(f.after)!==f.selected_git_blob)throw Error("endpoints "+f.filename);let s=f.before;for(const st of f.stages){if(gitBlob(s)!==st.before_git_blob)throw Error("before "+st.name);for(const p of [...st.spans].reverse()){if(s.slice(p.offset,p.offset+p.before.length)!==p.before)throw Error("position "+st.name);s=s.slice(0,p.offset)+p.after+s.slice(p.offset+p.before.length);}if(gitBlob(s)!==st.after_git_blob)throw Error("after "+st.name);count++;}if(s!==f.after)throw Error("forward "+f.filename);for(const st of [...f.stages].reverse()){for(const p of [...st.spans].reverse()){const at=p.offset+st.spans.filter(x=>x.offset<p.offset).reduce((n,x)=>n+x.after.length-x.before.length,0);if(s.slice(at,at+p.after.length)!==p.after)throw Error("inverse "+st.name);s=s.slice(0,at)+p.before+s.slice(at+p.after.length);}if(gitBlob(s)!==st.before_git_blob)throw Error("inverse hash "+st.name);}if(s!==f.before)throw Error("whole inverse "+f.filename);}return count;}
function args(header){const out=[];let depth=0,start=0;for(let i=0;i<header.length;i++){if(header[i]==="("){if(depth===0)start=i+1;depth++;}else if(header[i]===")"){depth--;if(depth===0){const b=header.slice(start,i),c=b.indexOf(":");if(c>=0)out.push(...b.slice(0,c).trim().split(/\s+/));}}}return out;}
function balance(s){s=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");const stack=[],pairs={")":"(","]":"[","}":"{","⟩":"⟨"};for(const c of s){if("([{⟨".includes(c))stack.push(c);else if(")]}⟩".includes(c)&&stack.pop()!==pairs[c])return false;}return stack.length===0;}

const old=input.original,s=input.selected,a=input.api,oa=input.original_api;
check("Original Clock identity",gitBlob(old)==="f4de3950ad419966cf4a3fd31883364412727d14");
check("Selected repaired identity",gitBlob(s)==="5207a3b59edc247497c92b80195729de356335ed");
check("Exact actual diagnostic identity",gitBlob(input.diagnostic_source)==="a3f1b15edb2a01d437a0641b6ecbdb510eec4719");
check("Original run and failed phase",input.diagnostic.run_id==="51917189506"&&input.diagnostic.build_phase.status==="failed"&&input.diagnostic.build_phase.returncode===1);
const errors=[...input.diagnostic.build_phase.diagnostic_tail.matchAll(/error: [^\n]*ZeroGapTwoElevenIncomingClock\.lean:(\d+):(\d+): ([^\n]*)/g)].map(x=>({line:Number(x[1]),column:Number(x[2]),message:x[3]}));
check("All eight measured Clock diagnostic sites",same(errors.map(x=>x.line),[95,111,131,162,174,195,211,218]));
check("Seven measured no-goals errors",errors.filter(x=>x.message==="no goals to be solved").length===7);
check("Measured bound failure at111:50",errors[1].column===50&&errors[1].message==="omega could not prove the goal:");
check("Two complete source/API forward inverses",input.inverse.files.length===2&&verify(input.inverse)===11);
check("Eight source proof edits only",input.inverse.files[0].stages.length===8);
check("Three API pin substitutions only",input.inverse.files[1].stages.length===3);
const sourceStages=input.inverse.files[0].stages;
check("Seven exact trailing decide-line deletions",sourceStages.filter(x=>x.spans[0].after==="").length===7&&sourceStages.filter(x=>x.spans[0].after==="").every(x=>/^\s+decide\n$/.test(x.spans[0].before)));
check("Exact existing-width premise substitution",sourceStages.find(x=>x.original_source_line===111).spans[0].before==="(by omega)"&&sourceStages.find(x=>x.original_source_line===111).spans[0].after==="(Nat.succ_le_of_lt hq.1)");
check("Original line111 actual bound context",old.split("\n")[110].trim()==="have hl1b := carry_bounded q L hq.2.2.1 1 (by omega)");
check("Every deletion directly follows its completing rw",sourceStages.filter(x=>x.spans[0].after==="").every(x=>old.split("\n")[x.original_source_line-2].trim().startsWith("rw [")));
check("Source has no remaining trailing decide",!/^\s+decide\s*$/m.test(s));
check("Actual positive-width hypothesis reused",s.includes("carry_bounded q L hq.2.2.1 1 (Nat.succ_le_of_lt hq.1)"));
check("Admissible provides the existing positive width",input.foundation.includes("def Admissible (L : Nat) (q : Nat → Nat) : Prop :=\n  0 < L"));
check("Imports unchanged",same([...old.matchAll(/^import .+$/gm)].map(x=>x[0]),[...s.matchAll(/^import .+$/gm)].map(x=>x[0])));
check("All resource options unchanged",same([...old.matchAll(/^set_option .+$/gm)].map(x=>x[0]),[...s.matchAll(/^set_option .+$/gm)].map(x=>x[0])));
check("Namespace unchanged",same([...old.matchAll(/^(?:namespace|end) .+$/gm)].map(x=>x[0]),[...s.matchAll(/^(?:namespace|end) .+$/gm)].map(x=>x[0])));
check("Profile definition exact",decl(old,"TwoElevenIncomingClockProfile")===decl(s,"TwoElevenIncomingClockProfile"));
const names=[...old.matchAll(/^(?:private )?(?:theorem|def) (\w+)/gm)].map(x=>x[1]);
check("Complete declaration inventory retained",same(names,[...s.matchAll(/^(?:private )?(?:theorem|def) (\w+)/gm)].map(x=>x[1])));
const changed=names.filter(n=>decl(old,n)!==decl(s,n));
check("Exactly four existing declaration bodies affected",same(changed,["all_clock_eleven_eighteen_impossible","growing_two_eleven_head","nongrowing_two_eleven_head","growing_one_five_head"]));
check("Public two-incoming body entirely exact",decl(old,"two_incoming_two_eleven_clock")===decl(s,"two_incoming_two_eleven_clock"));
check("All public full headers exact",a.public_endpoints.every(e=>s.split(e.header+" := by").length===2&&old.split(e.header+" := by").length===2));
check("Complete6/11 arities/order",same(a.public_endpoints.map(e=>e.arity),[6,11])&&a.public_endpoints.every(e=>same(args(e.header),e.explicit_arguments)));
check("No API mathematical field change",input.api_source===input.original_api_source.split("f4de3950ad419966cf4a3fd31883364412727d14").join("5207a3b59edc247497c92b80195729de356335ed"));
check("All three selected source bindings",a.ordered_sources[0].source_blob==="5207a3b59edc247497c92b80195729de356335ed"&&a.public_endpoints.every(e=>e.source_blob==="5207a3b59edc247497c92b80195729de356335ed"));
check("Full types blob unchanged",gitBlob(input.types)==="97b6801f8b2af142162bb0acf931cfd1f6ee5b2b");
check("Full imported audit unchanged",gitBlob(input.audit)==="b7b7f77ed07dd32bf82a457e7a04bbf610d06658");
check("Both complete unspecialized imported examples",a.public_endpoints.every(e=>input.audit.includes(e.header.replace("theorem "+e.endpoint,"example")+" := by")&&input.audit.includes("exact "+e.qualified_endpoint+" "+e.explicit_arguments.join(" "))&&input.audit.includes("#print axioms "+e.qualified_endpoint)));
check("Source axiom print scope unchanged",same([...old.matchAll(/^#print axioms .+$/gm)].map(x=>x[0]),[...s.matchAll(/^#print axioms .+$/gm)].map(x=>x[0])));
check("No unsafe/sorry/axiom/native mechanism",!/^\s*(?:axiom|constant|opaque|unsafe|elab)\b/m.test(s)&&!/\b(?:sorry|admit|native_decide|by_contra)\b/.test(s)&&!/#eval\b/.test(s));
check("Balanced repaired source",balance(s)&&balance(input.audit));
check("Selected source still native-pending",a.status==="SOURCE_ONLY_NATIVE_PENDING"&&a.native_executed===false&&a.native_acceptance===false);
return{schema:"p196-original223-clock-repair-author-checks-v1",status:"PASS_SOURCE_ONLY",check_count:checks.length,checks,diagnostic_errors:errors,source_git_blob:gitBlob(s),source_stages:8,api_stages:3,full_arguments:[6,11],public_statement_changes:0,new_caller_premises:0,resource_changes:0,lean_execution:false,native_status:"SELECTED_SOURCE_NOT_COMPILED"};
})