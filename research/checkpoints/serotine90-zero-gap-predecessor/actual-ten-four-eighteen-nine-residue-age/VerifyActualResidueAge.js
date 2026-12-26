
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




function scanHeader(header) {
 const start=/^theorem\s+([A-Za-z0-9_']+)/.exec(header); if(!start)throw Error("theorem header");
 let p=start[0].length; const args=[];
 while(p<header.length){
  while(/\s/.test(header[p]||"")&&p<header.length)p++;
  if(header[p]===":")return {short_name:start[1],argument_order:args,result:header.slice(p+1).trim()};
  if(header[p]!=="(")throw Error("Unexpected binder "+header.slice(p,p+30));
  const begin=p++;let depth=1,colon=-1;
  while(p<header.length&&depth){const ch=header[p];if(ch==="(")depth++;else if(ch===")")depth--;else if(ch===":"&&depth===1&&colon<0)colon=p;p++;}
  if(depth||colon<0)throw Error("Unclosed binder");
  const names=header.slice(begin+1,colon).trim().split(/\s+/);if(names.some(x=>!/[A-Za-z_][A-Za-z0-9_']*$/.test(x)))throw Error("binder names");
  args.push(...names);
 }
 throw Error("No result");
}
function stripLeanComments(src){
 let out="",p=0,depth=0,inStr=false;
 while(p<src.length){
  if(depth){if(src.slice(p,p+2)==="/-"){depth++;p+=2;}else if(src.slice(p,p+2)==="-/"){depth--;p+=2;}else{if(src[p]==="\n")out+="\n";p++;}continue;}
  if(!inStr&&src.slice(p,p+2)==="/-"){depth=1;p+=2;continue;}
  if(!inStr&&src.slice(p,p+2)==="--"){while(p<src.length&&src[p]!=="\n")p++;continue;}
  const ch=src[p++];out+=ch;if(ch==='"'&&src[p-2]!=="\\")inStr=!inStr;
 }if(depth)throw Error("Unclosed comment");return out;
}
function fullHeader(src,shortName) {
 const rx=new RegExp("^theorem "+shortName+"(?=\\s|:)","m");const m=rx.exec(src);if(!m)throw Error("Missing "+shortName);
 const end=src.indexOf(" := by",m.index);if(end<0)throw Error("No proof boundary "+shortName);
 return src.slice(m.index,end);
}
function valuesDeep(value){if(typeof value==="string")return[value];if(value&&typeof value==="object")return Object.values(value).flatMap(valuesDeep);return[];}
function occurrences(s,q){if(!q)throw Error("empty needle");return s.split(q).length-1;}


function verifyActualResidueAge(input) {
  const checks=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const ck=(name,ok)=>{if(!ok)throw Error(name);checks.push({name,status:"PASS"});};
  const f=input.files,src=f.source.content,api=JSON.parse(f.api.content),ty=JSON.parse(f.types.content),
    au=f.audit.content,iv=JSON.parse(input.inverse.content),e=input.exact_expected;
  const mod=e.module,name=e.endpoint,fq=mod+"."+name;
  const sourceOf=n=>{const r=input.exact_source_closure[n];if(!r)throw Error("Missing "+n);return r.content;};
  const parent=sourceOf(e.direct_imports[0]),geo=sourceOf(e.direct_imports[1]),
    res=sourceOf(e.direct_imports[2]),m3=sourceOf(e.direct_imports[3]),
    foundation=sourceOf("P196.Foundations.LychrelDigitSums");
  const has=t=>src.includes(t),all=ts=>ts.every(has);
  for(const [role,r]of Object.entries(f))
    ck("Whole "+role+" identity",gitBlob(r.content)===r.git_blob&&utf8(r.content).length===r.utf8_bytes);
  for(const [module,r]of Object.entries(input.exact_source_closure))
    ck("Closure identity "+module,gitBlob(r.content)===r.git_blob&&utf8(r.content).length===r.utf8_bytes);
  ck("Alternative mod3 identity",gitBlob(input.alternative_mod3.content)===input.alternative_mod3.git_blob&&utf8(input.alternative_mod3.content).length===10094);
  ck("Whole inverse identity",gitBlob(input.inverse.content)===input.inverse.git_blob);
  const h=fullHeader(src,name),p=scanHeader(h),ph=fullHeader(parent,"actual196_ten_four_eighteen_nine_sharp_age"),pp=scanHeader(ph);
  ck("Physical full9 header",h===input.target_header&&p.argument_order.length===9&&same(p.argument_order,e.argument_order));
  ck("All original9 callers unchanged",ph===input.parent_header&&same(p.argument_order,pp.argument_order)&&
    h.replace(name,pp.short_name).replace("26 ≤ k ∧ 15 ≤ L","24 ≤ k ∧ 14 ≤ L")===ph);
  ck("Exact strengthened result",p.result===e.final_result);
  ck("Complete API/type/identity bindings",api.endpoints.length===1&&ty.endpoints.length===1&&
    api.endpoints[0].full_public_type===h&&ty.endpoints[0].full_public_type===h&&
    api.endpoints[0].explicit_argument_count===9&&ty.endpoints[0].explicit_argument_count===9&&
    same(api.endpoints[0].argument_order,e.argument_order)&&same(ty.endpoints[0].argument_order,e.argument_order)&&
    api.source_git_blob===f.source.git_blob&&ty.source_git_blob===f.source.git_blob&&
    api.full_types_git_blob===f.types.git_blob&&api.full_imported_audit_git_blob===f.audit.git_blob);
  ck("Exact four direct imports",same([...src.matchAll(/^import (.+)$/gm)].map(m=>m[1]),e.direct_imports));
  ck("Actual direct dependency pins",api.dependencies.every(x=>input.exact_source_closure[x.module]?.git_blob===x.source_git_blob));
  const seen=new Set();
  function visit(n){if(seen.has(n))return;seen.add(n);for(const m of sourceOf(n).matchAll(/^import (P196\.[^\s]+)/gm))visit(m[1]);}
  visit(mod);
  ck("Complete19-source closure",seen.size===19&&seen.size===Object.keys(input.exact_source_closure).length&&
    api.closure.node_count===19&&api.closure.nodes.every(n=>seen.has(n.module)&&input.exact_source_closure[n.module].git_blob===n.source_git_blob));
  const bare=stripLeanComments(src);
  ck("No unsafe/incomplete/private access",!/\b(?:sorry|admit|axiom|native_decide|unsafe|elab|by_contra|norm_num)\b/.test(bare)&&!bare.includes("_private"));
  ck("No invariant reproof or new history choice",!/\binduction\b|\bcanonical_exists\b|\bchoose\b/.test(bare));
  ck("Only one public endpoint",same([...bare.matchAll(/^theorem\s+(\S+)/gm)].map(m=>m[1]),[name])&&!/^private theorem|^def /m.test(src));
  ck("Unchanged parent options",same(src.match(/^set_option .+$/gm),parent.match(/^set_option .+$/gm)));
  ck("Complete imported audit and @check",au.split(h.replace(/^theorem\s+\S+/,"example")+" := by").length===2&&
    au.includes("exact "+fq+" "+e.argument_order.join(" ")+"\n")&&au.includes("#check @"+fq+"\n"));
  ck("Exact source axiom audit",same([...src.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[name]));
  const numeric=sourceOf("P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourEighteenNineSixthColumnReturn");
  ck("Complete retained canonical definition",input.preserved_parent_definition.length>800&&numeric.includes(input.preserved_parent_definition)&&
    api.retained_complete_canonical_definition===input.preserved_parent_definition&&ty.retained_complete_canonical_definition===input.preserved_parent_definition);
  ck("Eight witnesses and17 facts unchanged",same(api.proof_binding.retained_witnesses,e.original_witnesses)&&
    same(api.proof_binding.retained_facts,e.original_facts)&&e.original_witnesses.length===8&&e.original_facts.length===17);
  ck("Whole result retained before destructuring",all(["have hRetained := hOld\n  obtain ⟨a, A, b, B, c, C, v, V","exact ⟨hRetained, hk26, hL15⟩"]));
  ck("One complete sharp-age call",src.split("obtain ⟨hOld, hk24, hL14⟩ := actual196_ten_four_eighteen_nine_sharp_age\n    k d L hd hL h0 h1 h2 h3").length===2);
  const raw=sourceOf("P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFourIncomingReturn"),
    clock=sourceOf("P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock");
  ck("Exact profile projections",raw.includes("4 ≤ A ∧ 9 ≤ A ∧ carry a A = 0 ∧")&&clock.includes("4 ≤ V ∧ 5 ≤ Q ∧ V+1 = Q ∧")&&all(["haProfile.2.2.1","hClock.2.2.1"]));
  ck("SAME target width identities",all(["simpa only [nextWidth, haNG, if_true] using hAL","have hCeq : C = L := by omega"]));
  ck("SAME full24 geometry call",has("V C B A hvAdm hcAdm hbAdm haAdm hVC hCB hBA hvc hcb hba")&&
    [0,1,2,3].every(i=>has("((hda "+i+" (by omega)).symm.trans h"+i+")"))&&
    has("      hV13\n    obtain ⟨hPrior, hC14, hB14, hA14, hShape⟩"));
  ck("Original oldest canonical time/function",all([
    "have hv13 : Canonical (orbit 196 (k - 4)) v 13 := by\n      simpa only [hV13] using hv",
    "have hShape13 : WidthThirteenCenterShape (columnSum v 13) := by"]));
  ck("Actual centre half conversion",all([
    "have hCentrePair : columnSum v 13 6 = 2 * v 6 := by\n      change v 6 + v 6 = 2 * v 6",
    "have hCentreHalf : columnSum v 13 6 / 2 = v 6 := by\n      rw [hCentrePair]"]));
  let i=res.indexOf("def CentreShape "),j=res.indexOf("\nprivate theorem",i),rr=res.slice(i,j).trim();
  rr=rr.slice(rr.indexOf(":=")+2).trim().replace(/\bthird\b/g,"v 3").replace(/\bfourth\b/g,"v 4")
    .replace(/\bfifth\b/g,"v 5").replace(/\bcentreDigit\b/g,"v 6 / 2");
  i=geo.indexOf("def WidthThirteenCenterShape ");j=geo.indexOf("\n/--",i);
  let gg=geo.slice(i,j).trim(),marker="v 6 = 2 * (v 6 / 2) ∧";
  gg=gg.slice(gg.indexOf(marker)+marker.length).trim();
  ck("Complete four-branch shape equivalence",rr.trim().length>0&&gg[0]==="("&&gg.at(-1)===")"&&
    rr.replace(/\s+/g,"")===gg.slice(1,-1).replace(/\s+/g,""));
  ck("Shape uses SAME actual centre digit",all([
    "change CentreShape (columnSum v 13 3) (columnSum v 13 4)\n      (columnSum v 13 5) (columnSum v 13 6 / 2) at hCases",
    "simpa only [hCentreHalf] using hCases"]));
  ck("Public canonical residue full9 call",has("canonical_thirteen_profile_mod_eleven_forces_mod_three\n        (orbit 196 (k - 4)) v hv13 hv0 hv1 hv2 hv3 hDigitShape h11")&&
    api.exact_public_supplier_headers.canonical_residue===fullHeader(res,"canonical_thirteen_profile_mod_eleven_forces_mod_three"));
  ck("Late-mod11 same time/guard",has("AstraModular.orbit_mod11_eq_zero_of_six_le\n        196 (k - 4) (by decide) (by omega)")&&
    24-4>=6&&api.exact_public_supplier_headers.foundation.orbit_mod11_eq_zero_of_six_le===fullHeader(foundation,"orbit_mod11_eq_zero_of_six_le"));
  ck("Existing mod3 contradiction at same time",has("exact Agent315.TemporalColumn99.orbit196_mod3_ne_zero (k - 4) h3zero")&&
    m3.includes("namespace Agent315.TemporalColumn99")&&api.exact_public_supplier_headers.existing_mod3===fullHeader(m3,"orbit196_mod3_ne_zero"));
  const imports=s=>[...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
  ck("Smaller existing supplier with equal closure",utf8(m3).length===957&&same(imports(m3),["P196.Foundations.LychrelDigitSums"])&&
    same(imports(input.alternative_mod3.content),imports(m3)));
  const unresolved=api.dependencies.find(x=>x.module===e.unresolved_existing_object);
  ck("Object/trace/key authority explicitly unresolved",unresolved.original_object_authority===null&&
    unresolved.original_trace_authority===null&&unresolved.accepted_module_key===null&&
    api.mod3_selection.object_trace_authority_asserted===false&&api.closure.original_object_authority_asserted===false);
  ck("SAME-c final affine bounds",all(["have hL15 : 15 ≤ L := by omega","have hC15 : 15 ≤ C := by omega",
    "have hCUpperActual : 2 * C ≤ k + 4 := by omega","have hk26 : 26 ≤ k := by omega"])&&2*15-4===26);
  ck("Actual time/width/length supplier headers",["numeric196_width_bounds","decimalLength_of_canonical","orbit_add"].every(n=>
    api.exact_public_supplier_headers.foundation[n]===fullHeader(foundation,n)));
  let stages=0;
  function stage(s){
    if(gitBlob(s.full_before)!==s.before_git_blob||gitBlob(s.full_after)!==s.after_git_blob||
      utf8(s.full_before).length!==s.before_utf8_bytes||utf8(s.full_after).length!==s.after_utf8_bytes)throw Error("Stage identity");
    let t=s.full_before;
    for(const r of s.replacements){
      if(t.slice(r.start_utf16,r.start_utf16+r.before.length)!==r.before)throw Error("Forward span");
      t=t.slice(0,r.start_utf16)+r.after+t.slice(r.start_utf16+r.before.length);
    }
    if(t!==s.full_after)throw Error("Complete forward");
    for(const r of [...s.replacements].reverse()){
      if(t.slice(r.start_utf16,r.start_utf16+r.after.length)!==r.after)throw Error("Reverse span");
      t=t.slice(0,r.start_utf16)+r.before+t.slice(r.start_utf16+r.after.length);
    }
    if(t!==s.full_before)throw Error("Complete inverse");stages++;
  }
  ck("Four complete file creations",iv.files.length===4&&iv.files.every(x=>f[x.role]&&x.stages.length===1&&
    x.stages[0].full_before===""&&x.stages[0].full_after===f[x.role].content&&x.selected_git_blob===f[x.role].git_blob));
  for(const file of iv.files)for(const s of file.stages)stage(s);
  const hs=iv.public_header_correspondence.stages;
  ck("Two exact header stages",hs.length===2&&hs[0].full_before===ph&&hs[0].full_after===hs[1].full_before&&
    hs[1].full_after===h&&iv.public_header_correspondence.new_caller_premises===0);
  for(const s of hs)stage(s);
  ck("All6 complete inverses",stages===6);
  ck("Both unchanged parent proof blocks",iv.unchanged_parent_proof_fragments.length===2&&
    iv.unchanged_parent_proof_fragments.every(x=>x.content.length>100&&gitBlob(x.content)===x.git_blob&&
    parent.slice(x.parent_start_utf16,x.parent_start_utf16+x.content.length)===x.content&&
    src.slice(x.selected_start_utf16,x.selected_start_utf16+x.content.length)===x.content));
  ck("Remaining actual supplier headers",api.exact_public_supplier_headers.sharp_age===ph&&
    api.exact_public_supplier_headers.width13_shape===fullHeader(geo,"four_incoming_ten_four_eighteen_nine_width_thirteen_center_shape"));
  ck("No census or residue reproof",input.supplied_census_data===null&&input.new_orbit_or_residue_calculations===0&&
    api.scope.new_census===0&&api.scope.new_residue_proofs===0&&api.scope.orbit_invariant_reproofs===0);
  ck("No native/provider/ref or frozen gate change",input.native_calls===0&&input.provider_calls===0&&input.ref_changes===0&&
    api.native_status==="PENDING"&&!api.scope.frozen6_changed&&!api.scope.frozen18_changed&&!api.scope.active13_changed);
  return {schema:"p196-actual-residue-age-author-checks-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",
    source_git_blob:f.source.git_blob,check_count:checks.length,checks,public_arguments:9,full_endpoint_count:1,
    entire_canonical_result_retained:true,unchanged_history_witnesses:8,unchanged_history_facts:17,
    complete_creation_stages:4,header_stages:2,exact_source_closure:seen.size,
    original_mod3_object_authority:"UNRESOLVED",new_caller_premises:0,new_residue_proofs:0,new_censuses:0,
    native_invocations:0,provider_acquisitions:0,ref_mutations:0};
}
