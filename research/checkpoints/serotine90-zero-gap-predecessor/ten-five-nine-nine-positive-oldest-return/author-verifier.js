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
function verify(input){
 const checks=[];
 const ok=(id,condition,evidence={})=>{if(!condition)throw Error("FAIL "+id);checks.push({id,status:"PASS",...evidence});};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const imports=s=>[...s.matchAll(/^import ([A-Za-z0-9_'.]+)\s*$/gm)].map(m=>m[1]);
 const header=(s,name)=>{const m=new RegExp("^theorem "+name+"(?:\\s|$)","m").exec(s);if(!m)throw Error(name);const end=s.indexOf(" := by",m.index);if(end<0)throw Error("proof boundary");return s.slice(m.index,end);};
 const definition=(s,name)=>{const m=new RegExp("^def "+name+"\\s","m").exec(s);if(!m)throw Error(name);const end=s.indexOf("\n\n",m.index);return s.slice(m.index,end<0?s.length:end);};
 function splitTop(s,token){
  let round=0,square=0,angle=0,from=0;const out=[];
  for(let i=0;i<s.length;i++){
   const c=s[i];if(c==="(")round++;else if(c===")")round--;else if(c==="[")square++;else if(c==="]")square--;else if(c==="⟨")angle++;else if(c==="⟩")angle--;
   if(round===0&&square===0&&angle===0&&s.startsWith(token,i)){out.push(s.slice(from,i).trim());from=i+token.length;i+=token.length-1;}
  }out.push(s.slice(from).trim());return out;
 }
 function stripLean(s){
  let out="",i=0,depth=0,str=false;
  while(i<s.length){
   if(depth){if(s.startsWith("/-",i)){depth++;i+=2;}else if(s.startsWith("-/",i)){depth--;i+=2;}else{if(s[i]==="\n")out+="\n";i++;}continue;}
   if(str){if(s[i]==="\\"){i+=2;}else if(s[i]==='"'){str=false;out+=" ";i++;}else{if(s[i]==="\n")out+="\n";i++;}continue;}
   if(s.startsWith("/-",i)){depth=1;out+=" ";i+=2;continue;}
   if(s.startsWith("--",i)){while(i<s.length&&s[i]!=="\n")i++;continue;}
   if(s[i]==='"'){str=true;out+=" ";i++;continue;}
   out+=s[i++];
  }
  if(depth||str)throw Error("Unterminated Lean lexical block");
  return out;
 }
 const rows=input.rows,core=rows[0],actual=rows[1],attachment=rows[2],src=attachment.body,original=input.original_supplier;
 const rawPins={core:"f696889c0ae88ae8a4151f8c43fd56eb51baee97",actual:"94479d60c14bea9ffaf7d4f53c59cfc9b8c4520c",core_audit:"2a69bbe9f42d7185e4f83d1708e3aa8e8260e670",actual_audit:"326c2c0acb8b7bde424fde2361aca01ea8510632"};
 ok("supplier.complete-handoff-pin",gitBlob(input.supplier_handoff)==="1437253cfd41dad57c486b0f43da351c9978754d");
 for(const[k,pin]of Object.entries(rawPins))ok("supplier.original."+k,gitBlob(original[k])===pin,{git_blob:pin});
 ok("supplier.core-body-unchanged",core.body===original.core&&core.source_git_blob===rawPins.core);
 ok("supplier.actual-import-only",actual.body===original.actual.replace("import P196Research82.BWideCThreeTenThirteenEighteenCore\n","import P196.Research82.BWideCThreeTenThirteenEighteenCore\n"));
 ok("supplier.core-audit-import-only",core.audit===original.core_audit.replace("import P196Research82.BWideCThreeTenThirteenEighteenCore\n","import P196.Research82.BWideCThreeTenThirteenEighteenCore\n"));
 ok("supplier.actual-audit-import-only",actual.audit===original.actual_audit.replace("import P196Research82.BWideCThreeTenThirteenEighteenActual\n","import P196.Research82.BWideCThreeTenThirteenEighteenActual\n"));
 for(const r of rows){
  ok("source.hash."+r.key,gitBlob(r.body)===r.source_git_blob&&utf8(r.body).length===r.source_bytes);
  ok("audit.hash."+r.key,gitBlob(r.audit)===r.audit_git_blob&&utf8(r.audit).length===r.audit_bytes);
  ok("module.path."+r.key,r.canonical_path==="lean/"+r.module.replaceAll(".","/")+".lean"&&r.module.startsWith("P196."));
  ok("namespace.literal."+r.key,r.body.includes("namespace "+r.declaration_namespace+"\n")&&r.body.trimEnd().endsWith("end "+r.declaration_namespace));
  ok("source.safe-syntax."+r.key,!/\b(?:sorry|admit|native_decide|axiom|unsafe|run_cmd|run_elab|implemented_by|elab)\b|#eval/.test(stripLean(r.body)));
 }
 const helper=input.inverse;
 for(const p of helper.import_transport_pairs)ok("inverse.import."+p.key,runPair(p.before,p.after,p.stages)&&p.stages.length===1&&p.stages[0].occurrences===1&&p.stages[0].old_text.startsWith("import ")&&p.stages[0].new_text.startsWith("import "));
 ok("inverse.complete-parent-definition",runPair(helper.parent_definition_pair.before,helper.parent_definition_pair.after,helper.parent_definition_pair.stages));
 ok("inverse.complete-public-header",runPair(helper.parent_header_pair.before,helper.parent_header_pair.after,helper.parent_header_pair.stages));
 for(const p of helper.creation_pairs)ok("inverse.creation."+p.key,p.before===""&&runPair(p.before,p.after,p.stages)&&input.records.some(r=>r.key===p.key&&r.body===p.after));
 for(const key of ["api","types","graph"]){
  const record=input.records.find(r=>r.key===key);
  ok("record.parsed."+key,record&&eq(JSON.parse(record.body),input[key]));
 }
 ok("record.source-audit-bodies",rows.every(r=>r.key==="supplier_core"||input.records.some(x=>x.key===r.key+"_source"&&x.body===r.body))&&rows.every(r=>input.records.some(x=>x.key===r.key+"_audit"&&x.body===r.audit)));
 ok("inverse.scope",eq(helper.counts,{import_transport_files:3,import_transport_spans:3,definition_spans:2,header_spans:2,full_creations:6,total_stages:13,total_positions:13}));
 ok("inverse.unchanged-core",helper.unchanged_supplier_core.body===core.body&&helper.unchanged_supplier_core.git_blob===rawPins.core);
 ok("config.lake-pin",gitBlob(input.evidence.lakefile)==="c042d94099d3a864983ba27e588b25363f244414");
 ok("config.library-is-P196",input.evidence.lakefile.includes('name = "P196"\nglobs = ["P196.+"]'));
 ok("config.verifier-pin",gitBlob(input.evidence.verifier)==="10fbd2b28ebef21370adac7f9a18f0a91632b5d3");
 ok("config.verifier-module-root",input.evidence.verifier.includes('p.startswith("lean/P196/")')&&input.evidence.verifier.includes('["lake", "build", *sorted(targets or [])]'));
 ok("config.source-parser-pin",gitBlob(input.evidence.source_parser)==="e5be91155c1263d12742047dee17bfc1a831b411");
 ok("config.central-registry-pin",gitBlob(input.evidence.central_registry)==="47438c0ba613448b9180b9e8dd20017d7324a369");
 const central=JSON.parse(input.evidence.central_registry),compat=["P196.Agent104P620Witness.ActualPrefix","P196.Agent104P620Witness.PalindromeBridge","P196.Agent104P620Witness.PrefixInverse"];
 ok("config.existing-owner-covers-three",compat.every(m=>central.projects.Agent119EightFamilies.modules.includes(m)));
 ok("config.supplier-compatibility-imports-unchanged",imports(core.body)[0]===compat[0]&&imports(actual.body)[1]===compat[1]);
 const graph=input.graph,sourceMap=input.closure_sources,order=graph.topological_order;
 ok("graph.complete16",graph.nodes.length===16&&order.length===16&&Object.keys(sourceMap).length===16&&new Set(order).size===16);
 for(const node of graph.nodes){
  const body=sourceMap[node.module];
  ok("graph.source."+node.module,typeof body==="string"&&gitBlob(body)===node.git_blob&&utf8(body).length===node.bytes&&eq(imports(body),node.imports));
  ok("graph.order."+node.module,node.imports.every(m=>m==="Std"||order.indexOf(m)>=0&&order.indexOf(m)<order.indexOf(node.module)));
 }
 ok("graph.internal-edges21",graph.nodes.reduce((n,x)=>n+x.imports.filter(m=>m!=="Std").length,0)===21);
 ok("graph.external-only-Std",eq(graph.external_imports,["Std"])&&graph.nodes.flatMap(n=>n.imports).every(m=>m==="Std"||order.includes(m)));
 ok("graph.new-root-last",order.at(-1)===attachment.module);
 ok("graph.sources-in-API",rows.every(r=>sourceMap[r.module]===r.body));
 ok("graph.accepted239-source-map",gitBlob(input.evidence.accepted239_constants)==="3fb33afcb1284ce86336a11ee69f8db337ae6213");
 const accepted=pyConstants(input.evidence.accepted239_constants);
 const acceptedBlobs=accepted.APPLICATION_BLOBS;
 const acceptedNodes=graph.nodes.filter(n=>acceptedBlobs[n.module]);
 ok("graph.accepted-source-pins",acceptedNodes.length===7&&acceptedNodes.every(n=>acceptedBlobs[n.module]===n.git_blob));
 const api=input.api,types=input.types;
 ok("api.endpoint-arguments",eq(api.endpoints.map(e=>e.argument_count),[5,7,6,10])&&api.endpoints.reduce((n,e)=>n+e.argument_count,0)===28);
 for(const e of api.endpoints){
  const r=rows.find(r=>r.module===e.physical_module),name=e.declaration.slice(e.declaration.lastIndexOf(".")+1),h=header(r.body,name),parsed=splitHeader(h);
  ok("api.full-header."+name,h===e.header&&e.proof_boundary===h+" := by"&&eq(parsed.args,e.explicit_arguments)&&parsed.result===e.result&&parsed.args.length===e.argument_count);
  const ex=h.replace("theorem "+name,"example");
  const auditHeaders=[...r.audit.matchAll(/^example\b[\s\S]*? := by/gm)].map(m=>m[0]);
  const normalized=s=>s.replace(/\s+/g," ").trim();
  ok("audit.full-example."+name,auditHeaders.some(ah=>normalized(ah)===normalized(ex+" := by"))&&r.audit.includes("exact "+e.declaration+"\n    "+e.explicit_arguments.join(" "))&&r.audit.includes("#print axioms "+e.declaration));
  const te=types.endpoints.find(t=>t.declaration===e.declaration);
  ok("types.full-header."+name,te&&te.header===h&&te.result===e.result&&te.proof_boundary===e.proof_boundary&&eq(te.explicit_arguments,e.explicit_arguments));
 }
 ok("audit.only-four-full-examples",rows.reduce((n,r)=>n+[...r.audit.matchAll(/^example\b/gm)].length,0)===4);
 ok("api.source-print-map",eq(api.source_prints,Object.fromEntries(rows.map(r=>[r.module,[...r.body.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1])]))));
 ok("api.source-private-print-distinct",api.source_prints[actual.module].includes("previous_columns")&&api.endpoints.every(e=>!e.declaration.endsWith(".previous_columns")));
 const parentSource=sourceMap["P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveNineNineFourIncomingReturn"];
 const pd=definition(parentSource,"CanonicalFourIncomingReturn"),nd=definition(src,"CanonicalFourIncomingPositiveReturn"),cond=definition(src,"PositiveOldestFourthReturn");
 ok("result.definition-exact",pd===api.parent.definition&&nd===api.support_definitions.CanonicalFourIncomingPositiveReturn&&cond===api.support_definitions.PositiveOldestFourthReturn);
 ok("result.types-support-definitions",eq(types.support_definitions,api.support_definitions));
 ok("result.parent-complete-prefix",nd===pd.replace("def CanonicalFourIncomingReturn","def CanonicalFourIncomingPositiveReturn")+" ∧\n    PositiveOldestFourthReturn (columnSum a A) (columnSum b B) (columnSum v V) A V");
 const oldFacts=splitTop(pd.slice(pd.indexOf(",\n")+2),"∧"),newFacts=splitTop(nd.slice(nd.indexOf(",\n")+2),"∧");
 ok("result.parent18-new19",oldFacts.length===18&&newFacts.length===19&&eq(oldFacts,newFacts.slice(0,18)));
 ok("result.same-eight-existentials",nd.includes("∃ a A b B c C v V,")&&pd.includes("∃ a A b B c C v V,"));
 const guards=splitTop(cond.split("Prop :=\n")[1],"→");
 ok("result.explicit-three-guards",guards.length===4&&eq(guards.slice(0,3),["carry a A = 0","b 2 = 6","b 3 = 17"]));
 const expectedFields=["4 ≤ V","v 0 = 10","v 1 = 4","v 2 = 18","v 3 = 9","carry v V = 1","carry v 1 = 1","carry v 2 = 0","carry v 3 = 1","carry v 4 = 1","carry v (V-1) = 0","carry v (V-2) = 1","carry v (V-3) = 0","carry v (V-4) = 0"];
 ok("result.full14-correlated-fields",eq(splitTop(guards[3],"∧"),expectedFields));
 const ph=header(parentSource,"actual196_ten_five_nine_nine_return"),nh=header(src,"actual196_ten_five_nine_nine_positive_oldest_return");
 ok("caller.complete-old-assumptions",nh===ph.replace("theorem actual196_ten_five_nine_nine_return","theorem actual196_ten_five_nine_nine_positive_oldest_return").replace("CanonicalFourIncomingReturn","CanonicalFourIncomingPositiveReturn"));
 ok("caller.exact-parent-call",src.includes("have hparent := actual196_ten_five_nine_nine_return\n    k d L hk hd hL h0 h1 h2 h3"));
 ok("caller.no-age-strengthening",nh.includes("(hk : 4 ≤ k)")&&!nh.includes("5 ≤ k")&&splitHeader(nh).args.length===10);
 const construct="exact ⟨a, A, b, B, c, C, v, V, ha, hb, hc, hv,\n    haAdm, hbAdm, hcAdm, hvAdm, hAL, hda, hBA, hba, hCB, hcb,\n    hVC, hvc, hprior, hreturnRetained, hpositive⟩";
 ok("result.full27-constructor",src.includes(construct)&&construct.slice(construct.indexOf("⟨")+1,-1).split(",").length===27);
 ok("result.old-return-retained-before-split",src.indexOf("have hreturnRetained := hreturn")<src.indexOf("rcases hreturn with hg | hng")&&src.includes("hprior, hreturnRetained, hpositive"));
 ok("proof.nearest-growing-branch-guard",src.includes("intro haNG hb2 hb3")&&src.includes("have haG : carry (columnSum a A) A = 1 := hg.1\n      omega"));
 ok("proof.three-other-tails-excluded",["h94","h99","h96"].every(x=>src.includes("have hwrong : columnSum b B 2 = 9 := "+x+".1\n          omega")));
 ok("proof.same-oldest-tail",src.includes("obtain ⟨_, _, _, _, _, _, _, _, hlast⟩ := h617\n          exact hlast"));
 ok("proof.same-oldest-call",src.includes("have hhead := positive_oldest_head\n        (k-4) V C v (columnSum c C) hv hclock holdest"));
 ok("proof.internal-positive-time",src.includes("have hs : 0 < s := by\n    by_cases hzero : s = 0")&&src.includes("(orbit 196 s) d V hd")&&src.includes("have hV : 4 ≤ V := hclock.1"));
 const foundation=sourceMap["P196.Foundations.LychrelDigitSums"];
 ok("proof.public-canonical-length-supplier",foundation.includes("theorem decimalLength_of_canonical (n : Nat) (d : Nat → Nat) (L : Nat)\n    (hc : Canonical n d L) : decimalLength n = L := by"));
 let n=196,length=0;while(n>0){n=Math.floor(n/10);length++;}
 ok("proof.only-initial-numeral-evaluation",length===3&&src.includes("have hinitial : DecimalQuantitativeMass.decimalLength 196 = 3 := by decide"));
 ok("proof.zero-time-width-contradiction",src.includes("rw [hzero] at hlength\n      change DecimalQuantitativeMass.decimalLength 196 = V at hlength")&&src.includes("have hV : 4 ≤ V := hclock.1\n      omega"));
 ok("proof.complete-actual7-call",src.includes("P196Research82.BWideCThreeTenThirteenEighteenActual.actual_ten_thirteen_eighteen_false\n        s V d hs hV hd hp"));
 ok("proof.paired-prefix",src.includes("have hp : wordPrefix (columnSum d V) 3 = [10,13,18]")&&src.includes("rw [hv0, hthirteen.1, htail.1]"));
 ok("proof.supplier-four-branch-retained",src.includes("rcases hhead with hfour | hthirteen\n  · exact hfour"));
 ok("proof.full14-output-constructor",src.includes("exact ⟨hV, hv0, hhead.1, hv2, hv3, hvG, hvl1,\n        hhead.2.1, hvl3, hvl4, hhead.2.2, hvh2, hvh3, hvh4⟩"));
 ok("proof.no-new-raw-incoming-construction",!src.includes("representation_next")&&!src.includes("previous_columns")&&!src.includes("numeric196_width_bounds"));
 const gs=sourceMap["P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineFourIncomingReturn"];
 const clock=sourceMap["P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock"];
 const tail=definition(gs,"OldestThirteenEight"),last=definition(gs,"ThirdOldestTail"),profile=definition(clock,"TwoElevenIncomingClockProfile");
 ok("proof.imported-oldest-tail-cuts",["v 2 = 18","carry v 3 = 1","carry v (V-2) = 1","v 3 = 9","carry v 4 = 1","carry v (V-3) = 0","carry v (V-4) = 0"].every(s=>tail.includes(s)));
 ok("proof.imported-b617-branch",last.includes("b 2 = 6 ∧ b 3 = 17")&&last.includes("OldestThirteenEight v V"));
 ok("proof.imported-clock-correlation",profile.includes("4 ≤ V")&&profile.includes("v 0 = 10")&&profile.includes("(v 1 = 4 ∧ carry v 2 = 0 ∧ carry v (V-1) = 0)")&&profile.includes("(v 1 = 13 ∧ carry v 2 = 1 ∧ carry v (V-1) = 1)"));
 ok("status.pending-not-kernel-acceptance",input.api.status==="SOURCE_ONLY_NATIVE_PENDING"&&input.graph.proof_custody.attachment==="SOURCE_ONLY_NATIVE_PENDING");
 return {schema:"p196-same-positive-fourth-return-author-result-v1",status:"PASS",checks_passed:checks.length,checks,scope:{public_new:1,existing_supplier_full:[5,7,6],new_full:10,same_witnesses:8,parent_fields:18,conditional_fields:14,dependency_modules:16,internal_import_edges:21,import_only_spans:3,caller_age_unchanged:true,native_execution:false,provider_acquisition:false,new_scalar_census:false}};
}
return verify;
