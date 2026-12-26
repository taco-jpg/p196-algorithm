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


function stableJSON(v) {
  if(Array.isArray(v)) return "["+v.map(stableJSON).join(",")+"]";
  if(v&&typeof v==="object") return "{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+stableJSON(v[k])).join(",")+"}";
  return JSON.stringify(v);
}
function identical(a,b){return stableJSON(a)===stableJSON(b);}
function pyJSONGlobals(source){
  const matches=[...source.matchAll(/^([A-Z][A-Z0-9_]*) = /gm)], out={};
  for(let i=0;i<matches.length;i++){
    const m=matches[i],end=i+1<matches.length?matches[i+1].index:source.length;
    try{out[m[1]]=JSON.parse(source.slice(m.index+m[0].length,end).trim());}catch(_){}
  }
  return out;
}
function topDef(source,name){
  const start=source.indexOf("def "+name+"(");
  if(start<0)throw Error("Missing function "+name);
  const ends=[source.indexOf("\ndef ",start+1),source.indexOf('\nif __name__ == "__main__":',start+1)].filter(x=>x>=0);
  return source.slice(start,ends.length?Math.min(...ends):source.length).trimEnd();
}
function pythonDelimiterSanity(source){
  const stack=[];let i=0,strings=0;
  while(i<source.length){
    const ch=source[i];
    if(ch==="#"){const n=source.indexOf("\n",i);i=n<0?source.length:n+1;continue;}
    if(ch==='"'||ch==="'"){
      const triple=source.slice(i,i+3)===ch.repeat(3),quote=ch.repeat(triple?3:1);
      i+=quote.length;let closed=false;
      while(i<source.length){
        if(source[i]==="\\"){i+=2;continue;}
        if(source.slice(i,i+quote.length)===quote){i+=quote.length;closed=true;strings++;break;}
        i++;
      }
      if(!closed)throw Error("Unclosed Python string");
      continue;
    }
    if("([{".includes(ch))stack.push(ch);
    else if(")]}".includes(ch)){
      const expected={")":"(","]":"[","}":"{"}[ch];
      if(stack.pop()!==expected)throw Error("Mismatched Python delimiter at "+i);
    }
    i++;
  }
  if(stack.length)throw Error("Unclosed Python delimiter");
  if(/^\t/m.test(source))throw Error("Tab indentation");
  return {strings,balanced_delimiters:true,python_ast_executed:false};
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
function pyExports(wrapper,targets){
 const out=new Set(["__file__","__name__",...[...wrapper.matchAll(/^(?:def )?([A-Za-z_]\w*)\s*(?:=|\()/gm)].map(m=>m[1])]);
 for(const match of wrapper.matchAll(/for _name in \(([\s\S]*?)\):/g)){
  for(const m of match[1].matchAll(/"([A-Za-z_]\w*)"/g))out.add(m[1]);
 }
 for(const name of Object.keys(targets))out.add(name);
 return out;
}
function refs(source,prefix){return [...new Set([...source.matchAll(new RegExp("\\b"+prefix+"\\.([A-Za-z_]\\w*)","g"))].map(m=>m[1]))].sort();}

function verifyNumeric(x){
  const checks=[];
  const ck=(name,pass,evidence={})=>{checks.push({id:checks.length+1,name,pass:!!pass,evidence});if(!pass)throw Error(name);};
  const s=x.source,a=x.api,E=a.endpoints,N=E.map(e=>e.short_name),flat=t=>t.replace(/\s+/g,"");
  ck("Complete source identity",gitBlob(s)==="bc23388c86253756654f3a700f5020d77d2904ce"&&utf8(s).length===4726);
  ck("Accepted Foundation identity",gitBlob(x.foundation)==="8a865176625283648a8a20dd2411ed77670eb0a2");
  ck("Unchanged raw profile identity",gitBlob(x.raw_profile)==="953e2a9c29e662ca596912aa62629669be44cda3");
  ck("Exact transport and orbit templates",gitBlob(x.template)==="283af19b1ba86c026d60653ea7338b9a14a1f2cc"&&gitBlob(x.orbit_template)==="51674ac49fd926b3cdd62649a6c601e46b3fb310");
  ck("Sole direct raw-profile import",identical([...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]),a.imports)&&a.imports.length===1&&a.imports[0]==="P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineIncomingProfile");
  ck("Two ordinary public endpoints",identical([...s.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),N)&&N.length===2&&!/^(?:private theorem|def|abbrev|structure|axiom|opaque|elab)\b/m.test(s));
  ck("API and source-only status",a.source_git_blob===gitBlob(s)&&a.status==="SOURCE_ONLY_NATIVE_PENDING"&&a.native_status==="PENDING");
  const orders=[["n","d","L","hn","hd","hL","h0","h1","h2","h3"],["k","d","L","hk","hd","hL","h0","h1","h2","h3"]];
  for(let i=0;i<2;i++){
    const e=E[i],h=e.full_public_type,parts=h.split(" :\n    ∃"),r=parts[1];
    ck("Exact full header boundary "+i,h.length>700&&s.split(h+" := by").length===2);
    ck("All10 explicit input arguments "+i,identical([...parts[0].matchAll(/\((\w+)\s*:/g)].map(m=>m[1]),orders[i])&&identical(e.argument_order,orders[i])&&e.explicit_argument_count===10);
    ck("Three result witnesses "+i,identical([...r.slice(0,r.indexOf("      Canonical")).matchAll(/\((\w+)\s*:/g)].map(m=>m[1]),["a","V","v"])&&e.witnesses.length===3);
    const fields=r.slice(r.indexOf("      Canonical")).split("∧").map(t=>t.trim().replace(/^\((∀[\s\S]*)\)$/,"$1"));
    ck("All22 full output fields "+i,fields.length===22&&identical(fields,e.output_conjuncts.map(f=>f.type)));
  }
  ck("Only original positivity/time and width inputs",E[0].full_public_type.includes("(hn : 0 < n) (hd : Canonical (orbit n 1) d L) (hL : 4 ≤ L)")&&E[1].full_public_type.includes("(hk : 1 ≤ k) (hd : Canonical (orbit 196 k) d L) (hL : 4 ≤ L)"));
  ck("Both target prefixes remain exact",E.every(e=>["(h0 : columnSum d L 0 = 10)","(h1 : columnSum d L 1 = 4)","(h2 : columnSum d L 2 = 18)","(h3 : columnSum d L 3 = 9)"].every(t=>e.full_public_type.includes(t))));
  const tuple=s.match(/  exact ⟨a, V, v, ([\s\S]*?)⟩\n\ntheorem/)[1].split(",").map(t=>t.trim());
  ck("All22 actual constructor bindings",identical(tuple,E[0].output_conjuncts.map(f=>f.binding)));
  ck("Nine literal nonempty accepted public API declarations",Object.keys(a.accepted_api_signatures).length===9&&Object.values(a.accepted_api_signatures).every(t=>t.length>45&&x.foundation.includes(t)));
  ck("Exact orbit1-to-step conversion",a.accepted_api_signatures["Lychrel196.orbit"]==="def orbit (n : Nat) : Nat → Nat\n  | 0 => n\n  | k + 1 => step (orbit n k)"&&s.includes("have hdStep : Canonical (step n) d L := by\n    simpa only [Lychrel196.orbit] using hd"));
  const original=x.template.slice(x.template.indexOf("  obtain ⟨a, V, ha⟩"),x.template.indexOf("  exact all_clock_ten_fourteen"));
  const transformed=original.replace(/\bhd\b/g,"hdStep");
  ck("Whole canonical transport reused with exactly two hypothesis-name edits",(original.match(/\bhd\b/g)||[]).length===2&&transformed===a.template_provenance.full_transport_block&&original===a.template_provenance.original_transport_block&&s.includes(transformed));
  ck("Exact canonical predecessor and paired row",s.includes("DecimalDigits.canonical_exists n hn")&&s.includes("let v : Nat → Nat := columnSum a V")&&s.includes("NormalizationBridge.canonical_admissible n a V ha"));
  ck("Exact SAME predecessor public transport",s.includes("FoldedDecimal.representation_next\n    n a v V ha (fun _ _ => rfl)"));
  ck("Width from both canonical representations",s.includes("(step n) e (nextWidth v V) he).symm.trans")&&s.includes("(DecimalQuantitativeMass.decimalLength_of_canonical (step n) d L hdStep)"));
  ck("Preserved supplied d via same-value pair equality",s.includes("(step n) (step n) d e L hdStep he).mp rfl")&&s.includes("exact (hsame i hi).trans (hrep i hi)"));
  ck("Exactly one full8 raw-profile call",s.split("ten_four_eighteen_nine_incoming_profile v V hv (by omega)").length===2&&a.raw_profile_full_type===x.raw_api.endpoints[0].full_public_type&&x.raw_profile.includes(a.raw_profile_full_type+" := by"));
  ck("Four physical output transports",[0,1,2,3].every(i=>s.includes("((hjoin "+i+" (by omega)).symm.trans h"+i+")")));
  const obtained=s.match(/  obtain ⟨hV, hV9, hNG, ([\s\S]*?)⟩ :=\n    ten_four_eighteen/)[0].split("⟨")[1].split("⟩")[0].split(",").map(t=>t.trim());
  ck("All15 raw fields retained",identical(obtained,a.raw_profile_field_binding)&&obtained.length===15&&obtained.every(t=>tuple.includes(t)));
  ck("Nongrowth derives exact source-target width",s.includes("have hVL : V = L := by\n    simpa [nextWidth, hNG] using hW")&&E[0].output_conjuncts[8].type==="9 ≤ L");
  ck("Both width-nine conclusions add no premise",E.every(e=>e.output_conjuncts.some(f=>f.type==="9 ≤ V")&&e.output_conjuncts.some(f=>f.type==="9 ≤ L")&&!e.full_public_type.split(" :\n    ∃")[0].includes("9 ≤")));
  const act=s.slice(s.indexOf("theorem "+N[1]),s.indexOf("\n#print axioms"));
  ck("Actual predecessor time from hk",act.includes("have hage : k - 1 + 1 = k := by omega")&&act.includes("(LychrelCertificates.orbit_add 196 (k - 1) 1).symm")&&act.includes("simpa only [hage] using h"));
  ck("Actual SAME supplied d L and all four hypotheses retained",act.includes("have hcan : Canonical (orbit (orbit 196 (k - 1)) 1) d L := by\n    rw [htime]\n    exact hd")&&act.includes("(orbit 196 (k - 1)) d L\n    (DecimalDigits.orbit_positive 196 (by decide) (k - 1))\n    hcan hL h0 h1 h2 h3"));
  const ob=x.orbit_template.slice(x.orbit_template.indexOf("  have hage :"),x.orbit_template.indexOf("  exact two_reverse"));
  const nb=act.slice(act.indexOf("  have hage :"),act.indexOf("  exact one_reverse"));
  ck("Actual time block follows existing public orbit_add pattern",flat(ob.replace(/\b2\b/g,"1"))===flat(nb));
  for(let i=0;i<2;i++){
    const e=E[i],ex=e.full_public_type.replace("theorem "+e.short_name,"example");
    ck("Full10 imported example "+i,x.audit.split(ex+" := by").length===2&&x.audit.includes("exact "+e.short_name+" "+e.argument_order.join(" ")));
  }
  ck("Two unspecialized imported checks",x.audit.match(/^example\b/gm)?.length===2&&E.every(e=>x.audit.includes("#check @"+e.name)));
  ck("Exact two source axiom endpoints",identical([...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),N));
  ck("Full types artifact literal correspondence",identical(x.types.explicit_argument_counts,[10,10])&&identical(x.types.output_conjunct_counts,[22,22])&&E.every(e=>x.types.types[e.name]===e.full_public_type)&&x.types.source_git_blob===gitBlob(s));
  ck("No hidden support or imported-private escape",Object.keys(a.full_support_definitions).length===0&&a.private_support_declarations.length===0&&!/\b(?:sorry|admit|axiom|unsafe|native_decide|mkPrivateNameCore|mkConst|by_contra)\b/.test(s.replace(/#print axioms/g,"")));
  ck("No scalar reproof or resource expansion",!/\b(?:folded_emission_no_overflow|folded_emission_overflow|carry_bounded|by_cases|induction)\b/.test(s)&&identical([...s.matchAll(/^set_option .+$/gm)].map(m=>m[0]),["set_option autoImplicit false","set_option Elab.async false"]));
  const inv=verifyJournal(x.inverse);
  ck("Four full creation inverses",inv.length===4&&inv.every(r=>r.stages===1&&r.positions===1));
  ck("Template edit exact forward and inverse",x.inverse.template_correspondence.before.replace(/\bhd\b/g,"hdStep")===x.inverse.template_correspondence.after&&x.inverse.template_correspondence.after.replace(/\bhdStep\b/g,"hd")===x.inverse.template_correspondence.before);
  ck("Inverse binds exact current four files",x.inverse.files[0].after===s&&x.inverse.files[1].after===JSON.stringify(a,null,2)+"\n"&&x.inverse.files[2].after===JSON.stringify(x.types,null,2)+"\n"&&x.inverse.files[3].after===x.audit);
  ck("Separate source-only scope",x.notes.gate_scope.includes("not included")&&a.compiler_invocations===0&&a.enumeration_queries===0&&x.notes.actions.new_census===0&&a.dependencies[0].status==="SOURCE_REVIEWED_NATIVE_PENDING");
  return {schema:"p196-ten-four-eighteen-nine-incoming-numeric-author-checks-v1",status:"PASS",check_count:checks.length,checks,creation_inverse:inv,explicit_arguments:[10,10],witness_counts:[3,3],output_conjunct_counts:[22,22],constructor_bindings:E.map(e=>({endpoint:e.name,fields:e.output_conjuncts})),execution:{javascript_source_correspondence:true,lean_invocations:0,python_invocations:0,candidate_enumerations:0,graph_searches:0,provider_acquisitions:0,ref_changes:0},qualification:"Source/API correspondence only; mathematical peer and native verification remain separate."};
}
return verifyNumeric(input);
})