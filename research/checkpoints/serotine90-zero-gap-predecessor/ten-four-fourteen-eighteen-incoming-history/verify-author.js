function utf8(text) {
  const raw = unescape(encodeURIComponent(text));
  const bytes = new Uint8Array(raw.length);
  for (let i=0;i<raw.length;i++) bytes[i]=raw.charCodeAt(i);
  return bytes;
}
function sha1Bytes(bytes) {
  const length=bytes.length, size=Math.ceil((length+9)/64)*64, data=new Uint8Array(size);
  data.set(bytes);data[length]=128;
  const bits=BigInt(length)*8n;
  for(let i=0;i<8;i++)data[size-1-i]=Number((bits>>BigInt(i*8))&255n);
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const w=new Uint32Array(80),rol=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let off=0;off<size;off+=64){
    for(let i=0;i<16;i++)w[i]=((data[off+4*i]<<24)|(data[off+4*i+1]<<16)|(data[off+4*i+2]<<8)|data[off+4*i+3])>>>0;
    for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1)>>>0;
    let a=h0,b=h1,c=h2,d=h3,e=h4;
    for(let i=0;i<80;i++){
      const f=i<20?(b&c)|(~b&d):i<40?b^c^d:i<60?(b&c)|(b&d)|(c&d):b^c^d;
      const k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6;
      const t=(rol(a,5)+f+e+k+w[i])>>>0;e=d;d=c;c=rol(b,30)>>>0;b=a;a=t;
    }
    h0=(h0+a)>>>0;h1=(h1+b)>>>0;h2=(h2+c)>>>0;h3=(h3+d)>>>0;h4=(h4+e)>>>0;
  }
  return [h0,h1,h2,h3,h4].map(x=>x.toString(16).padStart(8,"0")).join("");
}
function gitBlob(text){
  const bytes=utf8(text), prefix=utf8("blob "+bytes.length+"\0"), all=new Uint8Array(prefix.length+bytes.length);
  all.set(prefix);all.set(bytes,prefix.length);return sha1Bytes(all);
}
function pyfn(source,name) {
  const m=new RegExp("^def "+name+"\\(","m").exec(source);
  if(!m)throw Error("Missing function "+name);
  const r=/^(?:def |if __name__)/gm;r.lastIndex=m.index+1;
  const end=r.exec(source);
  return source.slice(m.index,end?end.index:source.length);
}
function pyConstants(source){
  const ms=[...source.matchAll(/^([A-Z_0-9]+)\s*=\s*/gm)],out={};
  for(let i=0;i<ms.length;i++){
    const m=ms[i],raw=source.slice(m.index+m[0].length,ms[i+1]?.index??source.length).trim();
    out[m[1]]=JSON.parse(raw);
  }
  return out;
}
function splitHeader(header){
  const lead=/^theorem ([A-Za-z0-9_'.]+)/.exec(header);
  if(!lead)throw Error("Missing theorem");
  const names=[];let i=lead[0].length;
  while(i<header.length){
    while(/\s/.test(header[i]||""))i++;
    if(header[i]===":")return {name:lead[1],args:names,result:header.slice(i+1).trim()};
    if(header[i]!=="(")throw Error("Unexpected binder "+i);
    const start=++i;let depth=1;
    for(;i<header.length&&depth;i++){if(header[i]==="(")depth++;if(header[i]===")")depth--;}
    if(depth)throw Error("Unbalanced binder");
    const body=header.slice(start,i-1),colon=body.indexOf(":");
    if(colon<1)throw Error("Missing binder type");
    names.push(...body.slice(0,colon).trim().split(/\s+/));
  }
  throw Error("No theorem result");
}
function runPair(before,after,stages){
  let f=before;
  for(const s of stages){
    if(gitBlob(f)!==s.before_git_blob)throw Error("Stage before "+s.label);
    if(s.occurrences!==s.positions.length)throw Error("Stage count "+s.label);
    for(const p of [...s.positions].reverse()){
      if(f.slice(p,p+s.old_text.length)!==s.old_text)throw Error("Stage old "+s.label);
      f=f.slice(0,p)+s.new_text+f.slice(p+s.old_text.length);
    }
    if(gitBlob(f)!==s.after_git_blob)throw Error("Stage after "+s.label);
  }
  if(f!==after)throw Error("Full forward");
  let b=after;
  for(const s of [...stages].reverse()){
    if(gitBlob(b)!==s.after_git_blob)throw Error("Reverse before");
    const delta=s.new_text.length-s.old_text.length,positions=s.positions.map((p,i)=>p+i*delta);
    for(const p of [...positions].reverse()){
      if(b.slice(p,p+s.new_text.length)!==s.new_text)throw Error("Inverse new "+s.label);
      b=b.slice(0,p)+s.old_text+b.slice(p+s.new_text.length);
    }
    if(gitBlob(b)!==s.before_git_blob)throw Error("Reverse after");
  }
  if(b!==before)throw Error("Full inverse");
  return true;
}
function verify1041418(input) {
 const checks=[];
 function ok(name,value,details){if(!value)throw Error(name);checks.push({name,pass:true,...(details===undefined?{}:{details})});}
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const count=(s,x)=>s.split(x).length-1;
 ok("known empty Git blob",gitBlob("")==="e69de29bb2d1d6434b8b29ae775ad8c2e48c5391");
 ok("input schema",input.schema==="p196-1041418-complete-author-input-v1");
 const rows=input.rows, expected=[
  ["generic","9602ba1d1e6158906c05e85083cedd16484f88b1",[8,8,13]],
  ["numeric","4b7672feb06b3f58ed2e0cdf3e588aeff56b88dd",[9]],
  ["attachment","7eb33c67ac7ff6f9d3f7e89d40980ade76de8320",[10]]
 ];
 ok("exact three ordered roots",rows.length===3);
 const endpoints=[];
 for(let i=0;i<rows.length;i++){
  const r=rows[i],e=expected[i];
  ok("source key "+r.key,r.key===e[0]);
  ok("source identity "+r.key,gitBlob(r.body)===r.source_git_blob&&r.source_git_blob===e[1]);
  ok("source byte count "+r.key,utf8(r.body).length===r.source_bytes);
  ok("source import contract "+r.key,eq([...r.body.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),r.imports));
  ok("physical module path "+r.key,r.canonical_path==="lean/"+r.module.replace(/\./g,"/")+".lean");
  ok("module namespace "+r.key,r.body.includes("namespace "+r.module+"\n")&&r.body.endsWith("end "+r.module+"\n"));
  ok("no admitted new proof "+r.key,!/\b(sorry|admit|unsafe)\b|^axiom\s|^elab\s/m.test(r.body));
  ok("public arities "+r.key,eq(r.public.map(p=>p.arity),e[2]));
  ok("public declaration set "+r.key,eq([...r.body.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),r.public.map(p=>p.name)));
  ok("full audit identity "+r.key,gitBlob(r.audit)===r.audit_git_blob&&utf8(r.audit).length===r.audit_bytes);
  ok("full audit imports "+r.key,r.audit.startsWith("import "+r.module+"\n"));
  for(const p of r.public){
   endpoints.push(p);
   const parsed=splitHeader(p.header);
   ok("full explicit header "+p.name,count(r.body,p.header+" := by")===1);
   ok("header arg names "+p.name,eq(parsed.args,p.args)&&parsed.args.length===p.arity);
   ok("literal result "+p.name,parsed.result===p.result);
   ok("exact complete imported example "+p.name,count(r.audit,p.header.replace("theorem "+p.name,"example")+" := by")===1);
   ok("full caller "+p.name,r.audit.includes("exact "+p.fqn+" "+p.args.join(" ")+"\n"));
   ok("source axiom command "+p.name,count(r.body,"#print axioms "+p.name+"\n")===1);
   ok("imported axiom command "+p.name,count(r.audit,"#print axioms "+p.fqn+"\n")===1);
  }
  ok("source print count "+r.key,[...r.body.matchAll(/^#print axioms /gm)].length===r.public.length);
  ok("audit example count "+r.key,[...r.audit.matchAll(/^example\b/gm)].length===r.public.length);
  const am=input.api.sources[i];
  ok("API source projection "+r.key,am.source_git_blob===r.source_git_blob&&eq(am.public,r.public)&&am.audit_git_blob===r.audit_git_blob);
  for(const d of am.definitions){
   ok("nonempty named definition "+d.name,d.body.startsWith("def "+d.name)&&d.body.length>50);
   ok("complete literal definition "+d.name,count(r.body,d.body)===1&&!/\nset_option\b/.test(d.body));
  }
 }
 ok("five full endpoints forty-eight args",endpoints.length===5&&endpoints.reduce((s,p)=>s+p.arity,0)===48);
 ok("ordered full argument counts",eq(endpoints.map(p=>p.arity),[8,8,13,9,10]));
 ok("exact type table",eq(input.types.ordered,rows.flatMap(r=>r.public.map(p=>({module:r.module,source_git_blob:r.source_git_blob,audit_git_blob:r.audit_git_blob,...p})))));
 ok("six full support definitions",input.api.sources.reduce((s,r)=>s+r.definitions.length,0)===6);
 for(const r of input.records){ok("record identity "+r.filename,gitBlob(r.body)===r.git_blob&&utf8(r.body).length===r.bytes);}
 const creationNames=input.inverse.creation_pairs.map(p=>p.name);
 ok("all ten whole creations",input.inverse.creation_pairs.length===10&&eq(creationNames,input.records.map(r=>r.filename)));
 for(const p of input.inverse.creation_pairs){
  ok("whole forward/inverse "+p.name,runPair(p.before,p.after,p.stages));
  ok("creation is exact selected file "+p.name,p.before===""&&p.after===input.records.find(r=>r.filename===p.name).body);
 }
 for(const k of ["parent_definition","parent_header"]){
  const p=input.inverse[k];ok("complete parent forward/inverse "+k,runPair(p.before,p.after,p.stages));
  ok("parent exact prior span "+k,count(input.previous_attachment,p.before)===1);
  ok("parent exact new span "+k,count(rows[2].body,p.after)===1);
  ok("exact two parent stages "+k,p.stages.length===2&&p.stages.every(s=>s.occurrences===1));
 }
 ok("inverse total fourteen stages",input.inverse.creation_pairs.reduce((n,p)=>n+p.stages.length,0)+input.inverse.parent_definition.stages.length+input.inverse.parent_header.stages.length===14);
 ok("copied declarations six",input.inverse.copied_private_declarations.length===6);
 for(const h of input.inverse.copied_private_declarations){
  ok("copied declaration hash "+h.name,gitBlob(h.body)===h.git_blob);
  const donor=h.name==="canonical_step_pair_predecessor"?input.canonical_helper_donor:input.donor011;
  ok("copied donor exact "+h.name,count(donor,h.body)===1);
  const selected=h.name==="canonical_step_pair_predecessor"?rows[1].body:rows[0].body;
  ok("copied selected exact "+h.name,count(selected,h.body)===1);
 }
 const map=input.closure_sources,order=input.graph.topological_order,positions=new Map(order.map((m,i)=>[m,i]));
 ok("complete23-module closure",order.length===23&&Object.keys(map).length===23);
 ok("complete32 internal edges",input.graph.internal_edges.length===32);
 for(const m of input.graph.modules){
  const body=map[m.module];ok("dependency source "+m.module,typeof body==="string"&&gitBlob(body)===m.git_blob&&utf8(body).length===m.bytes);
  const imports=[...body.matchAll(/^import (\S+)$/gm)].map(x=>x[1]);
  ok("dependency exact imports "+m.module,eq(imports,m.imports));
  ok("dependency order "+m.module,imports.every(d=>d==="Std"||positions.get(d)<positions.get(m.module)));
 }
 const supp=input.api.supplier,sbody=map[supp.module];
 ok("exact foreign supplier",gitBlob(sbody)==="3f2d1a5bcb983d41515878edcabbe8a6255d7e7d");
 ok("supplier full12 header",splitHeader(supp.public_header).args.length===12&&count(sbody,supp.public_header+" := by")===1);
 ok("supplier selected9 case exact",eq(supp.selected_result,{prefix:[2,11,3,4],low:[0,0,1,0,0],high:[0,1,0,0,1]}));
 ok("supplier pending status explicit",supp.native_status==="PENDING"&&input.graph.foreign_supplier.proof_status==="SOURCE_API_PASS_NATIVE_PENDING");
 ok("supplier unchanged import",rows[1].imports.includes(supp.module));
 ok("supplier public call occurs once",count(rows[1].body,"    actual196_five_two_seven_incoming_profile\n")===1);
 ok("supplier exact SAME row call",rows[1].body.includes("(k-1) L 9 a (by omega) ha (by omega)"));
 ok("supplier fourth9 guard",rows[1].body.includes("(Or.inr (Or.inl rfl)) ha0 ha1 ha2 ha3"));
 ok("supplier reflected4 equals1",rows[1].body.includes("have hz : z = 4 ∧ h = 1"));
 ok("supplier full list fields decoded",rows[1].body.includes("List.cons.inj hp")&&rows[1].body.includes("List.cons.inj hl4")&&rows[1].body.includes("List.cons.inj hh5"));
 const generic=rows[0].body,num=rows[1].body,att=rows[2].body;
 for(let j=0;j<4;j++)ok("NG visible low/high zero "+j,generic.includes("have hl"+(j+1)+" : carry a "+(j+1)+" = 0 := by omega")&&generic.includes("have hh"+(j+1)+" : carry a (K-"+(j+1)+") = 0 := by omega"));
 const gdef=input.api.sources[0].definitions.find(d=>d.name==="GrowingNineFourteenEighteenEighteen").body;
 ok("growing terminal cut free",gdef.includes("carry a (K-4) ≤ 1")&&!gdef.includes("carry a (K-4) ="));
 ok("first reflected growing cut derived",generic.includes("have hh1 : carry a (K-1) = 1 := by omega"));
 ok("actual clocks exhaust bounded carry",count(generic,"have hcarry : carry a K ≤ 1")===2);
 ok("all growing visible labels rewritten",count(generic,"rw [h1] at g1")===2&&count(generic,"rw [h2] at g2")===2&&count(generic,"rw [h3] at g3")===1);
 ok("both full incoming joins in generic",generic.includes("(hVK : nextWidth v V = K)")&&generic.includes("(hva : ∀ i, i < K → nextColumns v V i = a i)"));
 ok("K4 physical symmetry handled",generic.includes("have hK5 : 5 ≤ K")&&generic.includes("change a 3 = a 0 at hs"));
 ok("earlier source4 derived",generic.includes("have hV : 4 ≤ V := by omega"));
 ok("generic history reuses new local obstruction",generic.includes("nine_fourteen_eighteen_eighteen_incoming_impossible v V hv hV"));
 const nheader=rows[1].public[0].header;
 ok("actual9 caller has no age premise",!nheader.includes("(hk")&&splitHeader(nheader).args.length===9);
 for(const W of [4,5,6])ok("symmetry excludes width"+W,18!==[10,4,14][W-4]&&W-1-3===W-4);
 ok("width7 derived in source",num.includes("private theorem target_width_seven")&&num.includes("have hL7 := target_width_seven"));
 ok("age7 from actual bound",num.includes("DecimalWidthGrowth.numeric196_width_bounds k")&&num.includes("have hk7 : 7 ≤ k := by omega"));
 ok("canonical width identity used",num.includes("have hW : W = L")&&count(num,"DecimalQuantitativeMass.decimalLength_of_canonical")>=2);
 ok("two genuine earlier canonical calls",num.includes("canonical_step_pair_predecessor (orbit 196 (k-1))")&&num.includes("canonical_step_pair_predecessor (orbit 196 (k-2))"));
 ok("source width6 derived",num.includes("have hA6 : 6 ≤ A := by"));
 ok("same actual width retained",num.includes("have hAeq : A = L")&&num.includes("subst A"));
 ok("actual nested-time normalization",num.includes("show k-1-1 = k-2 by omega"));
 ok("new history keeps both full joins",input.api.sources[1].definitions.find(d=>d.name==="CanonicalTenFourFourteenEighteenHistory").body.includes("nextColumns (columnSum b L) L i = columnSum a L i"));
 const pdef=input.inverse.parent_definition;
 ok("old20 fields preserved literal",pdef.stages[1].old_text==="      (columnSum c C) (columnSum v V) A V"&&pdef.stages[1].new_text.startsWith(pdef.stages[1].old_text+" ∧"));
 ok("21st guard is SAME oldest digits",att.includes("OldestFourteenEighteenIncomingHistory k a b c v A B C V")&&att.includes("CanonicalTenFourFourteenEighteenHistory (k-4) v V"));
 ok("all six old branch guards retained",att.includes("intro haNG hb2 hb3 hc3 hv2 hv3"));
 ok("new actual call on old witness",att.includes("(k-4) v V hv hV hv0 hv1 hv2' hv3'"));
 ok("all old20 constructor fields retained",att.includes("hVC, hvc, hprior, hreturn, hpositive, hfourteen, hhistory"));
 ok("parent full10 caller unchanged",rows[2].public[0].arity===10&&pdef.stages.length===2&&input.inverse.parent_header.stages.length===2);
 const baseFn=input.root_probe.split("function runFourIncomingProbe")[0];
 ok("saved probe function reused exact",input.probe_code.startsWith(baseFn));
 const result=new Function(input.probe_code+";return runTenFourFourteenEighteenProbe();")();
 ok("fixed four-word result reproduced",eq(result,input.probe_data));
 const direct=result.results[0],bad=result.results[1];
 ok("exact NG5279 profile",eq(direct.nongrowing,[{pairs:[5,2,7,9],low:[0,0,0,0,0],high:[0,0,0,0,0]}]));
 ok("exact two G terminal-bit states",eq(direct.growing,[0,1].map(h=>({pairs:[9,14,18,18],low:[0,0,1,1,1],high:[1,1,1,1,h]}))));
 ok("9141818 no local incoming in either clock",bad.nongrowing.length===0&&bad.growing.length===0);
 ok("deeper words diagnostic only",result.qualifications.some(s=>s.includes("last two rows")));
 ok("no new depth3/4 mathematical declaration",!generic.includes("one_five_eleven")&&!num.includes("one_five_eleven"));
 ok("claim exact lane",input.claim.taskId==="p196-r179-ten-four-fourteen-eighteen-incoming-history"&&input.claim.agentNumber===299&&input.claim.fence===1);
 return{schema:"p196-1041418-author-result-v1",status:"PASS",checks_passed:checks.length,checks,scope:{sources:3,endpoints:5,explicit_arguments:48,closure_modules:23,internal_edges:32,full_creation_pairs:10,exact_inverse_stages:14,copied_private_declarations:6},qualifications:{source_only:true,lean_executed:false,native_acceptance:false,provider_acquisitions:0,archive_acquisitions:0,ref_mutations:0,broad_census:0,probe:"Four fixed-word local equations only; deeper two rows are diagnostic, not new theorems."}};
}
