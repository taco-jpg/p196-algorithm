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

function verifyTransport(x){
 const checks=[];function ck(name,pass,evidence={}){checks.push({id:checks.length+1,name,pass:!!pass,evidence});if(!pass)throw Error(name);}
 const s=x.source,a=x.api,flat=t=>t.replace(/\s+/g,"");
 function decl(t,name){const m=new RegExp("^(?:private )?(?:theorem|def) "+name+"\\b","m").exec(t);if(!m)throw Error(name);const rest=t.slice(m.index),n=/\n(?:private theorem|theorem|def|#print|end)\b/.exec(rest);let out=rest.slice(0,n?n.index:rest.length).trimEnd();const doc=/\n\/--[\s\S]*?-\/\s*$/.exec(out);if(doc)out=out.slice(0,doc.index).trimEnd();return out;}
 function params(t){let depth=0,start=0,out=[];for(let i=t.indexOf("\n");i<t.length;i++){if(t[i]===":"&&!depth)break;if(t[i]==="("){if(!depth)start=i;depth++;}else if(t[i]===")"){depth--;if(!depth)out.push(...t.slice(start+1,i).split(":")[0].trim().split(/\s+/));}}return out;}
 function unparen(t){t=flat(t);if(t[0]!=="("||t[t.length-1]!==")")return t;let d=0;for(let i=0;i<t.length;i++){if(t[i]==="(")d++;if(t[i]===")")d--;if(!d&&i<t.length-1)return t;}return t.slice(1,-1);}
 ck("Exact complete6219-byte selected source",gitBlob(s)==="9def1a1d05539485c0b9be0ab77c56e2e12e5493"&&a.source_git_blob===gitBlob(s)&&utf8(s).length===6219);
 ck("Exact canonical template identity",gitBlob(x.template)==="c8a134c5df7edfaabdff0fee1f19da5234481f80");
 ck("Exact raw d227 identity and reviewed API",gitBlob(x.raw_source)==="d227c29e8c35dca0dee762da684d0b71e40367e7"&&gitBlob(x.raw_api_source)==="5dfcd543d4309854e065f734154acf2351dd90b0");
 ck("Accepted Foundation exact identity",gitBlob(x.foundation)==="8a865176625283648a8a20dd2411ed77670eb0a2");
 ck("Only selected raw module directly imported",identical([...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[x.raw_api.module])&&identical(a.imports,[x.raw_api.module]));
 ck("Dependency statuses preserved without acceptance promotion",a.dependencies[0].source_git_blob===gitBlob(x.raw_source)&&a.dependencies[0].status==="SOURCE_REVIEWED_NATIVE_PENDING"&&identical(a.dependencies.slice(1).map(d=>({module:d.module,source:d.source_git_blob,status:d.status})),x.raw_api.dependencies.map(d=>({module:d.module,source:d.source,status:d.status}))));
 ck("Two complete unspecialized10-argument public endpoints",a.endpoints.length===2&&s.match(/^theorem /gm)?.length===2&&a.endpoints.every(e=>e.explicit_argument_count===10&&s.split(e.full_public_type+" := by").length===2&&identical(params(e.full_public_type),e.argument_order)));
 ck("Exact full10 caller orders",identical(a.endpoints.map(e=>e.argument_order),[["n","d","L","hn","hd","hL","h0","h1","h2","h3"],["k","d","L","hk","hd","hL","h0","h1","h2","h3"]]));
 ck("Numeric positive four-step target and width4 only",a.endpoints[0].full_public_type.includes("(hn : 0 < n) (hd : Canonical (orbit n 4) d L) (hL : 4 ≤ L)")&&a.endpoints[0].full_public_type.endsWith("CanonicalFourIncoming n d L"));
 ck("Actual supplied target and existing four-step age",a.endpoints[1].full_public_type.includes("(hk : 4 ≤ k) (hd : Canonical (orbit 196 k) d L) (hL : 4 ≤ L)")&&a.endpoints[1].full_public_type.endsWith("CanonicalFourIncoming (orbit 196 (k-4)) d L"));
 ck("Four exact output coefficients retained in both headers",a.endpoints.every(e=>[10,4,18,9].every((v,i)=>e.full_public_type.includes("(h"+i+" : columnSum d L "+i+" = "+v+")"))));
 const def=a.full_support_definitions.CanonicalFourIncoming;
 ck("Complete nonempty result definition is exact",typeof def==="string"&&def.trim().length>0&&def===decl(s,"CanonicalFourIncoming")&&Object.keys(a.full_support_definitions).length===1);
 const ws=def.match(/∃ ([^,]+),/)[1].trim().split(/\s+/);
 ck("All eight existential witness names preserved",identical(ws,["a","A","b","B","c","C","v","V"])&&a.endpoints.every(e=>identical(e.witnesses.map(w=>w.name),ws)));
 const conjuncts=def.slice(def.indexOf(",")+1).split("∧").map(unparen);
 ck("All17 output fields map exactly to full result definition",conjuncts.length===17&&a.endpoints.every(e=>e.output_conjuncts.length===17&&identical(e.output_conjuncts.map(f=>unparen(f.type)),conjuncts)));
 ck("Four actual canonical states are retained",identical(a.endpoints[0].output_conjuncts.slice(0,4).map(f=>f.type),["Canonical (orbit n 3) a A","Canonical (orbit n 2) b B","Canonical (orbit n 1) c C","Canonical n v V"]));
 ck("All four admissibilities and all four finite width/row joins survive",a.endpoints[0].output_conjuncts.slice(4,16).every(f=>f.type.trim().length>0)&&def.includes("(∀ i, i < L → columnSum d L i = nextColumns (columnSum a A) A i)")&&["A","B","C"].every(w=>def.includes("i < "+w+" → nextColumns")));
 ck("Full raw result uses SAME four digit-derived pair rows",conjuncts[16]===flat("FourIncomingReturn (columnSum v V) (columnSum c C) (columnSum b B) (columnSum a A) V C B A")&&a.raw_full_support_definitions===x.raw_api.full_support_definitions&&a.raw_full23_type===x.raw_api.endpoints[0].full_public_type);
 const helper=decl(s,"canonical_step_pair_predecessor"),oldHelper=decl(x.template,"canonical_step_pair_predecessor");
 ck("Complete private canonical helper byte-exact donor",helper===oldHelper&&a.private_support_declarations.length===1&&a.private_support_declarations[0].full_declaration===helper&&a.private_support_declarations[0].git_blob===gitBlob(helper));
 ck("No new Foundation proof, all public signatures exact",Object.keys(a.accepted_api_signatures).length===9&&Object.values(a.accepted_api_signatures).every(t=>t.trim().length>0&&x.foundation.includes(t)));
 ck("Canonical existence chooses only the genuine positive predecessor",helper.includes("DecimalDigits.canonical_exists n hn")&&helper.includes("NormalizationBridge.canonical_admissible n a V ha"));
 ck("Next representation width is identified with supplied target",helper.includes("FoldedDecimal.representation_next\n    n a (columnSum a V) V ha (fun _ _ => rfl)")&&helper.includes("(step n) d L hd")&&helper.includes("rw [hW] at he hrep"));
 ck("Supplied target pair row is preserved by same-numeric equivalence",helper.includes("ReverseAddInverse.same_width_step_eq_iff_pair_sums\n      (step n) (step n) d e L hd he).mp rfl")&&helper.includes("exact (hsame i hi).trans (hrep i hi)"));
 const numeric=decl(s,a.endpoints[0].short_name),actual=decl(s,a.endpoints[1].short_name);
 ck("Exactly four predecessor constructions, no added existence premise",(numeric.match(/canonical_step_pair_predecessor/g)||[]).length===4&&["(orbit n 3) d L","(orbit n 2) a A","(orbit n 1) b B","n c C hn hc"].every(t=>numeric.includes("canonical_step_pair_predecessor "+t)));
 ck("Each earlier numeric state has actual positivity",["3","2","1"].every(k=>numeric.includes("(DecimalDigits.orbit_positive n hn "+k+")"))&&numeric.includes("canonical_step_pair_predecessor n c C hn hc"));
 ck("Three source-oriented finite joins are exact symmetries",numeric.includes("fun i hi => (hab i hi).symm")&&numeric.includes("fun i hi => (hbc i hi).symm")&&numeric.includes("fun i hi => (hcv i hi).symm"));
 ck("Single raw full23 invocation with grouped width then row joins",numeric.split("have hreturn := four_incoming_ten_four_eighteen_nine_return").length===2&&numeric.includes("V C B A hvAdm hcAdm hbAdm haAdm hVC hCB hBA hvc hcb hba"));
 ck("Raw23 API argument binding is complete and ordered",a.raw_argument_binding.length===23&&identical(a.raw_argument_binding.map(v=>v.argument),x.raw_api.endpoints[0].argument_order));
 ck("Raw target width and coefficients use SAME hAL/hda",numeric.includes("(by rw [hAL]; exact hL)")&&[0,1,2].every(i=>numeric.includes("((hda "+i+" (by omega)).symm.trans h"+i+")"))&&numeric.includes("rw [← hda 3 (by omega)]\n    exact h3"));
 const ctor=numeric.slice(numeric.lastIndexOf("exact ⟨")+7).trim().replace(/⟩$/,"").split(",").map(t=>t.trim());
 ck("Final constructor binds all8 witnesses plus17 fields",identical(ctor,[...ws,...a.endpoints[0].output_conjuncts.map(v=>v.binding)]));
 const oldActual=decl(x.template,"actual196_ten_fourteen_nine_nine_return");
 const oldActualBody=oldActual.slice(oldActual.indexOf(" := by")+6).replaceAll("four_reverse_add_ten_fourteen_nine_nine_return","four_reverse_add_ten_four_eighteen_nine_return");
 ck("Actual orbit proof body byte-exact template apart from callee name",actual.slice(actual.indexOf(" := by")+6)===oldActualBody);
 ck("Actual subtraction guarded and time equality preserves d/L",actual.includes("have hage : k-4+4 = k := by omega")&&actual.includes("(LychrelCertificates.orbit_add 196 (k-4) 4).symm")&&actual.includes("Canonical (orbit (orbit 196 (k-4)) 4) d L")&&actual.includes("rw [htime]\n    exact hd"));
 ck("Actual invokes positive genuine ancestor with no added clock/width input",actual.includes("(DecimalDigits.orbit_positive 196 (by decide) (k-4))")&&actual.includes("hcan hL h0 h1 h2 h3"));
 ck("Both complete imported examples and exact argument calls",a.endpoints.every(e=>x.audit.split(e.full_public_type.replace(/^theorem \w+/,"example")+" := by").length===2&&x.audit.includes("exact "+e.short_name+" "+e.argument_order.join(" ")))&&(x.audit.match(/^example$/gm)||[]).length===2);
 ck("Unspecialized imported checks and full axiom audits",a.endpoints.every(e=>x.audit.includes("#check @"+e.name)&&x.audit.includes("#print axioms "+e.name)));
 ck("Full type artifact includes both types and complete support",identical(x.types.explicit_argument_counts,[10,10])&&identical(x.types.output_conjunct_counts,[17,17])&&identical(x.types.witness_counts,[8,8])&&identical(x.types.full_support_definitions,a.full_support_definitions)&&a.endpoints.every(e=>x.types.types[e.name]===e.full_public_type));
 ck("Only two source axiom prints",identical([...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),a.endpoints.map(e=>e.short_name)));
 ck("Options and limits exact to canonical donor",identical([...s.matchAll(/^set_option .+$/gm)].map(m=>m[0]),[...x.template.matchAll(/^set_option .+$/gm)].map(m=>m[0])));
 ck("No unsafe proof escape or private imported-name access",!/\b(?:sorry|admit|axiom|unsafe|native_decide|elab|mkPrivateNameCore|mkConst|by_contra)\b/.test(s.replace(/#print axioms/g,"")));
 const iv=verifyJournal(x.inverse);
 ck("All four complete forward/inverse files reproduce",iv.length===4&&x.inverse.files[0].before===x.template&&x.inverse.files[0].after===s&&x.inverse.files[1].after===x.api_source&&x.inverse.files[2].after===x.types_source&&x.inverse.files[3].after===x.audit);
 ck("Exact11 source stages/18 positions plus three creations",x.inverse.files[0].stages.length===11&&x.inverse.files[0].stages.reduce((n,v)=>n+v.spans.length,0)===18&&x.inverse.files.slice(1).every(f=>f.before===""&&f.stages.length===1));
 ck("Native-pending necessary result, no census claim",a.status==="SOURCE_ONLY_NATIVE_PENDING"&&a.native_status==="PENDING"&&a.enumeration_queries===0&&a.compiler_invocations===0&&a.scope.includes("No additional predecessor")&&a.scope.includes("no whole P196 claim"));
 return{schema:"p196-ten-four-eighteen-nine-four-incoming-numeric-author-mechanical-v1",status:"PASS",check_count:checks.length,checks,complete_inverses:iv,helper_identity:gitBlob(helper),full_public_types:a.endpoints.map(e=>e.full_public_type),full_result_definition:def,constructor_field_binding:a.endpoints[0].output_conjuncts,raw_argument_binding:a.raw_argument_binding,execution:{javascript_source_checks:true,lean_or_python_execution:false,new_scalar_or_graph_queries:0,native:false,provider_acquisition:false,ref_changes:false}};
}
return verifyTransport(input);
})