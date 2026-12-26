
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

function equal(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function declarations(source){
 const ms=[...source.matchAll(/^(private )?(theorem|def) (\w+)/gm)];
 return ms.map((m,i)=>{const raw=source.slice(m.index,ms[i+1]?.index??source.length);
 return{name:m[3],private:!!m[1],kind:m[2],raw,start:m.index,
  header:m[2]==="theorem"?raw.slice(0,raw.indexOf(" := by")):raw};});
}
function verifyJournal(j){
 const records=[];
 for(const f of j.files){
  if(gitBlob(f.before)!==f.baseline_git_blob||gitBlob(f.after)!==f.selected_git_blob)throw Error("Journal endpoints "+f.filename);
  let s=f.before;
  for(const stage of f.stages){
   if(gitBlob(s)!==stage.before_git_blob)throw Error("Forward initial "+stage.name);
   for(const p of [...stage.spans].reverse()){
    if(s.slice(p.offset,p.offset+p.before.length)!==p.before)throw Error("Forward position "+stage.name);
    s=s.slice(0,p.offset)+p.after+s.slice(p.offset+p.before.length);
   }
   if(gitBlob(s)!==stage.after_git_blob)throw Error("Forward terminal "+stage.name);
  }
  if(s!==f.after)throw Error("Whole forward "+f.filename);
  for(const stage of [...f.stages].reverse()){
   if(gitBlob(s)!==stage.after_git_blob)throw Error("Inverse initial "+stage.name);
   for(const p of [...stage.spans].reverse()){
    const at=p.offset+stage.spans.filter(q=>q.offset<p.offset).reduce((n,q)=>n+q.after.length-q.before.length,0);
    if(s.slice(at,at+p.after.length)!==p.after)throw Error("Inverse position "+stage.name);
    s=s.slice(0,at)+p.before+s.slice(at+p.after.length);
   }
   if(gitBlob(s)!==stage.before_git_blob)throw Error("Inverse terminal "+stage.name);
  }
  if(s!==f.before)throw Error("Whole inverse "+f.filename);
  records.push({file:f.filename,stages:f.stages.length,positions:f.stages.reduce((n,x)=>n+x.spans.length,0),forward_exact:true,inverse_exact:true});
 }
 return records;
}

function verify211Repair(input){
 const checks=[];
 function check(name,pass,detail){checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});if(!pass)throw Error(name);}
 check("exact saved original211 log identity",gitBlob(input.original_log)===input.diagnostics.original_saved_log);
 const rawLine=input.original_log.split("\n").find(x=>x.includes('{"build_phase": {"diagnostic_tail":'));
 check("exact preserved stdout JSON exists",typeof rawLine==="string");
 const rawRecord=JSON.parse(rawLine.slice(rawLine.indexOf("{")));
 check("exact complete preserved stdout JSON matches",equal(rawRecord,input.diagnostics.exact_saved_stdout_record));
 check("available diagnostic tail is8000 characters",rawRecord.build_phase.diagnostic_tail.length===8000);
 check("earlier10509 location remains unknown",input.diagnostics.ten509_measured_error_location===null&&!/ZeroGapTenFiveZeroNineIncomingReturn\.lean:\d+/.test(rawRecord.build_phase.diagnostic_tail));
 check("raw report identity retained but raw body not acquired",input.diagnostics.report_identity.bytes===834998&&input.diagnostics.report_identity.computed_git_blob==="5a88cc18637ab1ad653c16b05588226b24a42fb1"&&input.diagnostics.report_body_acquired===false);
 const inverses=verifyJournal(input.journal);
 check("all three complete forward and inverse transformations",inverses.length===3&&inverses.every(x=>x.forward_exact&&x.inverse_exact));
 check("all68 actual intermediate identities",inverses.reduce((n,x)=>n+x.stages,0)===68&&inverses.reduce((n,x)=>n+x.positions,0)===68);
 const summary=[];let lowTotal=0,changedTotal=0;
 for(const f of input.journal.files){
  const api=input.api.modules.find(x=>x.module===f.module),old=declarations(f.before),fresh=declarations(f.after);
  check(f.name+": exact API source bindings",api.source_before===gitBlob(f.before)&&api.source_after===gitBlob(f.after));
  check(f.name+": complete declaration inventory unchanged",equal(old.map(x=>[x.name,x.private,x.kind]),fresh.map(x=>[x.name,x.private,x.kind])));
  check(f.name+": every private and public theorem type unchanged",old.every((x,i)=>x.kind!=="theorem"||x.header===fresh[i].header));
  check(f.name+": every public support definition unchanged",old.every((x,i)=>x.kind!=="def"||x.raw===fresh[i].raw));
  const publicStart=f.before.indexOf("\ntheorem ")+1,newPublicStart=f.after.indexOf("\ntheorem ")+1;
  check(f.name+": complete public main proof and audit suffix unchanged",publicStart>0&&newPublicStart>0&&f.before.slice(publicStart)===f.after.slice(newPublicStart));
  check(f.name+": exact full23 source header",api.explicit_arguments===23&&api.full_type.length>100&&f.before.includes(api.full_type+" := by")&&f.after.includes(api.full_type+" := by"));
  const example=api.full_type.replace(/^theorem \w+/,"example");
  check(f.name+": unchanged full imported example and unspecialized call",gitBlob(api.imported_audit_body)===api.imported_audit.git_blob&&api.imported_audit_body.includes(example+" := by")&&api.imported_audit_body.includes("exact "+api.endpoint+" v c b a V C B A hv hc hb ha hVC hvc hCB hcb hBA hba hW h0 h1 h2 h3"));
  check(f.name+": nonempty complete support definitions",Object.keys(api.full_support_definitions).length>0&&Object.values(api.full_support_definitions).every(s=>typeof s==="string"&&s.trim().length>20&&f.before.includes(s)&&f.after.includes(s)));
  check(f.name+": imports and all option values exact",equal(f.before.split("\n").filter(s=>/^(import |set_option )/.test(s)),f.after.split("\n").filter(s=>/^(import |set_option )/.test(s))));
  const common=["actual_column_bounds","actual_nongrowing_cell","growing_successor_emission","growing_width_three_mirror"];
  check(f.name+": all four common accepted-identity helper bodies exact",common.every(n=>old.find(d=>d.name===n).raw===fresh.find(d=>d.name===n).raw));
  const changed=old.filter((x,i)=>x.raw!==fresh[i].raw);
  check(f.name+": changes confined to existing private scalar proofs",changed.every(x=>x.private&&x.kind==="theorem"&&x.raw.includes("have hl1eq")));
  changedTotal+=changed.length;
  let count=0;
  for(const d of fresh.filter(d=>changed.some(x=>x.name===d.name))){
   const bound=Number(d.header.match(/\(hL : (\d+) ≤ L\)/)?.[1]);
   const newFacts=[...d.raw.matchAll(/  have hLow(\d)Bound : carry q (\d) ≤ 1 :=\n    carry_bounded q L hq\.2\.2\.1 (\d) \(by omega\)/g)];
   check(f.name+":"+d.name+": all new low bounds derive from admissibility at valid indices",Number.isInteger(bound)&&newFacts.length===input.bound_counts[f.name][d.name]&&newFacts.every(m=>m[1]===m[2]&&m[2]===m[3]&&Number(m[1])<=bound));
   count+=newFacts.length;
  }
  lowTotal+=count;
  check(f.name+": no proof escape or resource workaround",!/(^|\n)\s*(?:axiom|unsafe|elab|opaque)\b|\b(?:sorry|admit|native_decide)\b/.test(f.after));
  summary.push({name:f.name,module:f.module,original:f.baseline_git_blob,repaired:f.selected_git_blob,private_contexts:changed.map(x=>x.name),derived_low_bounds:count,public_arguments:23,audit_git_blob:api.imported_audit.git_blob});
 }
 check("all17 existing scalar contexts and62 derived low facts accounted for",changedTotal===17&&lowTotal===62);
 const second=input.journal.files.find(x=>x.name==="ten1499").after;
 check("four later hp2/hp3 subproofs normalize their own recurrence",
  [["htwo","hl3eq"],["heleven","hl3eq"],["hseven","hl4eq"],["hsixteen","hl4eq"]].every(([name,eq])=>second.includes("simp only ["+name+", hlow] at "+eq+" <;> omega")));
 check("original414 and429 coefficient subproofs also normalize emission and recurrence",second.includes("at ge2 hl3eq ht2 <;> omega")&&second.includes("at ge3 hl4eq ht3 <;> omega"));
 const third=input.journal.files.find(x=>x.name==="ten140").after;
 check("original317 and469/470 contexts retain actual bit cases",third.includes("simp only [hcut] at ge1 ht1 <;> omega")&&third.includes("simp only [hq1, hl2, hcut] at ge2 hl3eq ht2 <;> omega"));
 check("width3 boundaries and all full joins remain in public proofs",input.journal.files.every(x=>x.after.includes("growing_width_three_mirror")&&x.after.includes("(hvc : ∀ i, i < C → nextColumns v V i = c i)")&&x.after.includes("(hba : ∀ i, i < A → nextColumns b B i = a i)")));
 check("no native/provider/ref or new scalar census executed",input.actions.lean===0&&input.actions.python===0&&input.actions.providers===0&&input.actions.refs===0&&input.actions.new_census===0);
 return{schema:"p196-original211-private-proof-repair-author-checks-v1",status:"STATIC_PASS_SOURCE_ONLY_NATIVE_PENDING",check_count:checks.length,checks,inverses,source_summary:summary,derived_low_bounds:lowTotal,changed_private_contexts:changedTotal,public_arguments:69,
 limitations:{native_success_unmeasured:true,earlier10509_diagnostics_unavailable:true,raw_report_body_unacquired:true,resource_fit_unmeasured:true,no_new_mathematical_statement:true},
 diagnostic_map:input.diagnostics.visible_sites};
}

