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
function reviewActual21134HighCut(input){
 const checks=[];
 const files=Object.fromEntries(input.files.map(r=>[r.role,r]));
 const check=(id,condition,evidence=null)=>{if(!condition)throw Error("High-cut independent check failed: "+id);checks.push({id,status:"PASS",evidence});};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const body=k=>files[k].body, compact=s=>s.replace(/\s+/g," ").trim();
 const pins={source:"91c21b6357253517894d4d87632ff4f4421277b5",api:"270f04d0fe0341cd0cbfb8d35ce6e93f1a1cdc10",types:"99f0b84915d45b34133c031f693cfb0470af60c0",audit:"423ca50f9118b935b942af16f01ec6e5c184f983",parent:"44dd4841e51b088711318cb973336a81a4c92500",generic:"15e214da28e9a557f919cde2f104b6cb99f9d033",clock:"5207a3b59edc247497c92b80195729de356335ed",foundation:"8a865176625283648a8a20dd2411ed77670eb0a2",parent_audit:"f51618e84c2fa049044368fc567fa49d90d8ba58",parent_peer:"970706039473d67026b905c6d5c31e30d6711a98",inverse:"cceb4b5833abb4b2d8cf694d1c875eae0fa20a3c"};
 check("eleven_exact_unique_inputs",input.files.length===11&&Object.keys(files).length===11);
 for(const [role,pin]of Object.entries(pins))check("exact_input_"+role,files[role].git_blob===pin&&gitBlob(body(role))===pin&&utf8(body(role)).length===files[role].bytes,{git_blob:pin,bytes:files[role].bytes});
 const source=body("source"),parent=body("parent"),audit=body("audit"),api=JSON.parse(body("api")),types=JSON.parse(body("types")),inv=JSON.parse(body("inverse"));
 const endpoint="actual196_two_eleven_three_four_high_cut_incoming_profile";
 const parentName="actual196_two_eleven_three_four_incoming_profile";
 const module="P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCut";
 const headerFrom=(s,name)=>{const p=s.indexOf("theorem "+name);return s.slice(p,s.indexOf(":= by",p));};
 const header=headerFrom(source,endpoint),parentHeader=headerFrom(parent,parentName);
 check("one_public_theorem",eq([...source.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),[endpoint]));
 check("module_namespace_and_endpoint",api.module===module&&api.public_endpoint===module+"."+endpoint&&source.includes("namespace "+module+"\n")&&source.endsWith("end "+module+"\n"));
 check("full_type_and_api_literal_source",header===api.full_header&&header===types.full_public_header&&api.full_type===pins.types&&api.full_imported_audit===pins.audit&&api.source===pins.source);
 check("full10_argument_order",api.explicit_argument_count===10&&types.argument_count===10&&eq(api.explicit_arguments,["k","d","L","hd","hL","h0","h1","h2","h3","hHigh"])&&eq(types.explicit_arguments,api.explicit_arguments));
 check("parent_header_exact",parentHeader===api.parent_header_literal&&api.parent_source===pins.parent&&api.parent_full9_audit===pins.parent_audit);
 const oldCaller=parentHeader.slice(0,parentHeader.indexOf(" :\n    ∃"));
 const newCaller=header.slice(0,header.indexOf(" :\n    ∃"));
 const expectedCaller=oldCaller.replace("theorem "+parentName,"theorem "+endpoint)+"\n    (hHigh : carry (columnSum d L) (L-4) = 1)";
 check("sole_new_caller_is_physical_target_high_cut",newCaller===expectedCaller&&api.sole_additional_premise==="carry (columnSum d L) (L-4) = 1");
 check("no_caller_age_or_new_width_premise",!/\((?:hk|hage|hAge|hTime)\b/.test(newCaller)&&newCaller.includes("(hL : 4 ≤ L)")&&api.caller_age_premise===false);
 const oldResult=parentHeader.slice(parentHeader.indexOf("    ∃")).trimEnd();
 const newResult=header.slice(header.indexOf("    ∃")).trimEnd();
 check("entire_parent_result_is_literal_prefix",newResult===oldResult+" ∧\n      9 ≤ L ∧ 11 ≤ k");
 check("old22_new24_conjuncts",oldResult.split("∧").length===22&&newResult.split("∧").length===24&&api.retained_parent_fact_count===22&&api.total_conjuncts===24&&types.total_result_conjuncts===24);
 const witnesses=["q","v","V","a","b","c","h"];
 const facts=["hL8","hk9","hqcan","hvcan","hqAdm","hvAdm","hVQ","hQL","hvQ","hqd","hvq","hclock","hqHead","hqLow","hqHigh","ha","hb","hc","hh","hvHead","hvLow","hvHigh"];
 const obtain=source.match(/obtain ⟨([\s\S]*?)⟩ :=\n    actual196_two_eleven_three_four_incoming_profile/)[1].split(",").map(compact);
 const ctor=source.match(/exact ⟨([\s\S]*?)⟩\n\n#print/)[1].split(",").map(compact);
 check("same_seven_witnesses_and22_destructured_facts",eq(obtain,[...witnesses,...facts])&&eq(api.retained_witnesses,witnesses)&&eq(api.retained_fact_binding_order,facts));
 check("same31_constructor_bindings",eq(ctor,[...obtain,"hL9","hk11"])&&ctor.length===31);
 check("parent_full9_call_has_same_supplied_target",source.includes(parentName+"\n      k d L hd hL h0 h1 h2 h3"));
 check("retained_canonical_times_widths_and_both_full_joins",newResult.includes("Canonical (orbit 196 (k-1)) q L")&&newResult.includes("Canonical (orbit 196 (k-2)) v V")&&newResult.includes("(∀ i, i < L → nextColumns (columnSum q L) L i = columnSum d L i)")&&newResult.includes("(∀ i, i < L → nextColumns (columnSum v V) V i = columnSum q L i)"));
 check("all_actual_cuts_and_free_terminal_bit_preserved",newResult.includes("[1, a, b, c, h]")&&newResult.includes("a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1")&&api.canonical_rows_replaced===false);
 check("no_rechosen_predecessors",!source.includes("canonical_exists")&&!source.includes("canonical_step_pair_predecessor")&&!source.includes("representation_next"));
 check("carry_definition_exact_foundation",body("foundation").includes("def carry (q : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | i + 1 => (q i + carry q i) / 10"));
 const q=[2n,11n,3n,4n],cuts=[0n],rows=[];
 for(let i=0;i<q.length;i++){const next=(q[i]+cuts[i])/10n;rows.push({column:i,pair_value:String(q[i]),incoming_low:String(cuts[i]),sum:String(q[i]+cuts[i]),next_low:String(next)});cuts.push(next);}
 check("independent_four_cell_carry_calculation",eq(cuts.map(String),["0","0","1","0","0"])&&eq(rows,input.independent_carry_calculation.rows),{columns:q.map(String),cuts:cuts.map(String)});
 check("same_target_low4_local_proof",source.includes("have hLow4 : carry (columnSum d L) 4 = 0 := by\n    simp only [carry, h0, h1, h2, h3] <;> rfl"));
 check("width8_only_boundary_identification",source.includes("have hL9 : 9 ≤ L := by")&&source.includes("by_cases hwide : 9 ≤ L")&&source.includes("have hIndex : L-4 = 4 := by omega")&&8n-4n===4n);
 check("high_cut_contradiction_same_actual_carry",source.includes("have hZeroAtHigh : carry (columnSum d L) (L-4) = 0 := by\n        simpa only [hIndex] using hLow4\n      omega")&&cuts[4]===0n&&cuts[4]!==1n);
 const widthBlock=source.match(/  obtain ⟨e, W, he, hlower, hupper⟩ :=[\s\S]*?\(orbit 196 k\) d L hd\)/)[0];
 check("canonical_width_transport_literal_parent_block",parent.includes(widthBlock)&&widthBlock.includes("DecimalWidthGrowth.numeric196_width_bounds k")&&widthBlock.includes("(orbit 196 k) e W he).symm.trans")&&widthBlock.includes("(orbit 196 k) d L hd)"));
 check("foundation_numeric_width_bound_exact",body("foundation").includes("theorem numeric196_width_bounds (K : Nat) :\n    ∃ e W, Canonical (Lychrel196.orbit 196 K) e W ∧\n      K+11 ≤ 4*W ∧ 2*W ≤ K+7 := by"));
 check("foundation_canonical_width_unique_exact",body("foundation").includes("theorem decimalLength_of_canonical (n : Nat) (d : Nat → Nat) (L : Nat)\n    (hc : Canonical n d L) : decimalLength n = L := by"));
 const upper=[1n,-2n,7n],lower=[0n,1n,-9n];
 const age=upper.map((x,i)=>x+2n*lower[i]);
 check("independent_symbolic_age_certificate",eq(age.map(String),["1","0","-11"])&&source.includes("have hk11 : 11 ≤ k := by omega"),{variables:["k","L","constant"],upper_slack:upper.map(String),width_slack:lower.map(String),sum_upper_plus_twice_width:age.map(String)});
 check("no_generic_census_or_new_axiom",!/^\s*(?:axiom|constant|unsafe)\s|\bsorry\b|\badmit\b|\bnative_decide\b/m.test(source)&&api.new_generic_scalar_or_clock_lemmas===0&&api.fixed_carry_computation.candidate_enumeration===0);
 const exactExample=header.replace(/^theorem\s+\w+/,"example");
 check("full_imported_example_exact",audit.split(exactExample+":= by").length===2&&(audit.match(/^example\b/gm)||[]).length===1);
 check("full_imported10_application_exact",audit.includes("exact "+module+"."+endpoint+"\n    k d L hd hL h0 h1 h2 h3 hHigh"));
 check("source_and_imported_axiom_prints",source.includes("#print axioms "+endpoint)&&audit.includes("#print axioms "+module+"."+endpoint));
 check("header_delimiter_qualification_explicit",header.endsWith(" ")&&source.split(header+":= by").length===2&&source.split(header+" := by").length===1&&audit.split(exactExample+" := by").length===1,{exact_delimiter:":= by",trimmed_header_delimiter:" := by",ordinary_untrimmed_spaced_delimiter_matches:0});
 check("same_elaboration_options",eq(source.split("\n").filter(l=>l.startsWith("set_option ")),parent.split("\n").filter(l=>l.startsWith("set_option ")))&&eq(source.split("\n").filter(l=>l.startsWith("set_option ")),audit.split("\n").filter(l=>l.startsWith("set_option "))));
 const roles=["source","parent","generic","clock","foundation"];
 check("five_source_import_closure",api.source_import_closure.length===5);
 for(let i=0;i<roles.length;i++){
   const node=api.source_import_closure[i],role=roles[i];
   check("exact_import_edge_"+role,node.source===pins[role]&&eq(body(role).split("\n").filter(l=>l.startsWith("import ")),node.imports.map(m=>"import "+m)));
 }
 check("no_R134_runtime_import",api.inherited_R134_connection.imported_here===false&&!source.includes("import P196.Research134")&&api.inherited_R134_connection.native_authority_claim===false);
 const pp=JSON.parse(body("parent_peer"));
 check("reviewed_parent77_exact_and_pending",pp.selected_source===pins.parent&&pp.independent_check_count===77&&pp.native.run===null&&pp.native.accepted_key===null);
 check("new_statement_native_pending",api.native===null&&api.base===null&&api.run===null&&api.accepted_key===null&&types.native===null);
 let fileStages=0;
 const selectedPins=new Set([pins.source,pins.api,pins.types,pins.audit]);
 check("four_complete_creation_files",inv.files.length===4&&inv.file_count===4);
 for(const f of inv.files){
   check("creation_before_after_hash_"+f.after_git_blob,gitBlob(f.before)===f.before_git_blob&&gitBlob(f.after)===f.after_git_blob&&selectedPins.has(f.after_git_blob));
   check("creation_matches_read_selected_"+f.after_git_blob,Object.values(files).some(r=>r.git_blob===f.after_git_blob&&r.body===f.after));
   let live=f.before;
   for(const s of f.stages){if(live.slice(s.position,s.position+s.remove.length)!==s.remove)throw Error("Creation position differs");live=live.slice(0,s.position)+s.insert+live.slice(s.position+s.remove.length);fileStages++;}
   check("creation_complete_forward_"+f.after_git_blob,live===f.after);
   for(const s of [...f.stages].reverse()){if(live.slice(s.position,s.position+s.insert.length)!==s.insert)throw Error("Creation inverse position differs");live=live.slice(0,s.position)+s.remove+live.slice(s.position+s.insert.length);}
   check("creation_complete_inverse_"+f.after_git_blob,live===f.before&&f.before==="");
 }
 check("five_file_stages",fileStages===5&&inv.file_stage_count===5);
 check("header_journal_starts_actual_parent",inv.public_header.before===parentHeader&&inv.public_header.after===header);
 let h=inv.public_header.before;
 for(const s of inv.public_header.stages){if(h.slice(s.position,s.position+s.remove.length)!==s.remove)throw Error("Header stage differs");h=h.slice(0,s.position)+s.insert+h.slice(s.position+s.remove.length);}
 check("three_header_stages_forward",h===header&&inv.public_header.stages.length===3&&inv.header_stage_count===3);
 for(const s of [...inv.public_header.stages].reverse()){if(h.slice(s.position,s.position+s.insert.length)!==s.insert)throw Error("Header reverse differs");h=h.slice(0,s.position)+s.remove+h.slice(s.position+s.insert.length);}
 check("three_header_stages_inverse",h===parentHeader&&inv.total_stages===8&&inv.parent_source_unchanged===pins.parent);
 return {schema:"independent-actual21134-high-cut-checks-v1",status:"PASS",source_only:true,native_execution:false,new_orbit_or_transition_enumeration:false,count:checks.length,checks,carry_rows:rows,width_boundary:{L:8,reflected_cut:4,low_cut_value:0,required_high_value:1},age_linear_certificate:{variables:["k","L","constant"],sum:age.map(String)}};
}
