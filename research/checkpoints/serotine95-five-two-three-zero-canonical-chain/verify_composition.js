// Static author checks only; supply the immutable records in VERIFIER_INPUT_MANIFEST.json. No native process, original endpoint or binary object action.
function declarations(src){
 const marks=[...src.matchAll(/^(?:(private)\s+)?(theorem|def|lemma|abbrev)\s+([A-Za-z_][A-Za-z0-9_']*)/gm)];
 return marks.map((m,i)=>{const end=i+1<marks.length?marks[i+1].index:src.search(/^#print /m);let text=src.slice(m.index,end<0?src.length:end).trimEnd();text=text.replace(/\n\s*\/--[\s\S]*$/,"").trimEnd();const at=text.indexOf(":=");return{name:m[3],private:!!m[1],kind:m[2],raw_type:text.slice(m[0].length,at),text};});
}

function binderNames(type){
 let depth=0,start=-1,names=[];
 for(let i=0;i<type.length;i++){
  const c=type[i];
  if(depth===0&&c===":")break;
  if(c==="("||c==="{"||c==="["){if(depth===0)start=i;depth++;}
  else if(c===")"||c==="}"||c==="]"){depth--;if(depth===0&&start>=0){const body=type.slice(start+1,i);const colon=body.indexOf(":");if(colon>=0)names.push(...body.slice(0,colon).trim().split(/\s+/).filter(Boolean));start=-1;}}
 }
 return names;
}

function verifyFiveTwoThreeZeroComposition(I,U,G,declarations,binderNames){
 const checks=[],need=(id,v)=>{checks.push({id,status:v===true?"PASS":"FAIL"});if(v!==true)throw Error(id);},pin=t=>{const b=U.utf8encode(t),h=G.gitCreate(b.length);G.update(h,b);return{bytes:b.length,sha256:U.sha256(b),git_blob:G.finish(h)};};
 for(const [key,r] of Object.entries(I.records))need("actual_git_"+key,pin(r.content).git_blob===r.sha);
 const s=I.records.source.content,a=I.records.audit.content,ds=declarations(s),pub=ds.filter(x=>!x.private),old=declarations(I.records.old_source.content),mod=I.module;
 need("exact_two_public",pub.length===2&&pub[0].name==="actual196_five_two_three_zero_incoming_profile"&&pub[1].name==="actual196_five_two_three_zero_three_predecessor_profile");
 need("only_two_private_transport_helpers",ds.filter(x=>x.private).length===2&&ds.filter(x=>x.private).map(x=>x.name).join(",")==="same_canonical_columns,actual_predecessor");
 need("first_full_type_unchanged",pub[0].raw_type===old.find(x=>x.name===pub[0].name).raw_type);
 need("canonical_uniqueness_helper_exact",ds.find(x=>x.name==="same_canonical_columns").text===old.find(x=>x.name==="same_canonical_columns").text);
 need("imports_exact",JSON.stringify([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]))===JSON.stringify(I.imports));
 need("no_unverified_proof_tokens",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(s.replace(/^#print axioms.*$/gm,"")));
 need("strict_options_preserved",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"].every(x=>s.includes(x)&&a.includes(x)));
 const types={full_public_types:{},full_expanded_types:{},raw_public_types:{},raw_expanded_types:{}},args={};
 for(const t of pub){
  const f=mod+"."+t.name,rx=new RegExp("example([\\s\\S]*?):=\\s*"+f.replace(/\./g,"\\.")+"\\s*\\n\\s*k W d hk hc hW h0 h1 h2 h3");
  const matches=[...a.matchAll(/example([\s\S]*?):=\s*([A-Za-z0-9_.]+)\s*\n\s*k W d hk hc hW h0 h1 h2 h3/g)],m=matches.find(x=>x[2]===f);
  need(t.name+"_full_raw_audit",!!m&&m[1]===t.raw_type);
  need(t.name+"_ten_callers",JSON.stringify(binderNames(t.raw_type))===JSON.stringify(["k","W","d","hk","hc","hW","h0","h1","h2","h3"]));
  need(t.name+"_qualified_source_print",s.includes("#print axioms "+f+"\n")&&s.indexOf("#print axioms "+f)<s.indexOf("\nend "+mod));
  need(t.name+"_qualified_audit_print",a.includes("#print axioms "+f+"\n"));
  types.full_public_types[f]=t.raw_type.trim();types.full_expanded_types[f]=m[1].trim();types.raw_public_types[f]=t.raw_type;types.raw_expanded_types[f]=m[1];args[f]=binderNames(t.raw_type);
 }
 const d5=declarations(I.records.clock5.content),d2=declarations(I.records.clock2.content),dd=declarations(I.records.deeper.content);
 const calls=[
 ["ZeroGapFiveTwoIncomingGrowth","growing_five_two_impossible",d5,7],
 ["ZeroGapTwoElevenIncomingClock","two_incoming_two_eleven_clock",d2,11],
 ["TenFourSixZeroDeeperIncomingProfile","nongrowing_five_two_three_zero_profile",dd,9],
 ["TenFourSixZeroDeeperIncomingProfile","nongrowing_two_eleven_one_zero_profile",dd,9],
 ["TenFourSixZeroDeeperIncomingProfile","growing_one_five_ten_nine_profile",dd,9]
 ];
 const api=[];
 for(const [m,n,decls,c] of calls){const d=decls.find(x=>x.name===n);need(n+"_public_supplier",!!d&&!d.private);need(n+"_complete_argument_count",binderNames(d.raw_type).length===c);need(n+"_qualified_reuse",s.includes("P196.Actual196NongrowthAdjacency."+m+"."+n));api.push({module:"P196.Actual196NongrowthAdjacency."+m,theorem:n,full_type:d.raw_type.trim(),arguments:binderNames(d.raw_type)});}
 const chain=pub[1].text;
 need("three_same_actual_times",["(orbit 196 (k-1)) p W","(orbit 196 (k-2)) q W","(orbit 196 (k-3)) r (W-1)"].every(x=>pub[1].raw_type.includes(x)));
 need("three_full_output_joins",pub[1].raw_type.split("(∀ i : Nat, i < W →").length===4);
 need("clock_application_exact",chain.includes("(columnSum r V) (columnSum q Q) V Q har haq hrqWidth hrq"));
 need("clock_not_assumed_as_public_hypothesis",!pub[1].raw_type.slice(0,pub[1].raw_type.indexOf("∃")).includes("carry "));
 need("current_k3_width5_guards",pub[1].raw_type.includes("(hk : 3 ≤ k)")&&pub[1].raw_type.includes("(hW : 5 ≤ W)"));
 need("retained_affine_fourth_three_twelve",pub[1].raw_type.includes("[10,4+9*a,6+9*b,3+9*c]"));
 need("actual_all_four_high_bits",["a = carry","b = carry","c = carry","e = carry"].every(x=>pub[1].raw_type.includes(x)));
 need("all_carry_lists_retained",["[0,0,1,0,0]","[0,1,0,0,0]","[0,0,0,1,1]","[0,0,1,1,1]","[0,1,a,b,c]","[1,a,b,c,e]"].every(x=>pub[1].raw_type.includes(x)));
 need("explicit_width_transport",chain.includes("rw [hQ] at hcq haq hqpWidth hqp hqng")&&chain.includes("rw [hVW] at hcr har hV4 hrg hrqWidth hrq"));
 need("no_local_clock_or_scalar_reproof",ds.every(x=>!["NgCell","ng_cell","GrowingHead","growing_outer_at_most_ten","nongrowing_five_two_three_zero_profile","nongrowing_two_eleven_one_zero_profile","growing_one_five_ten_nine_profile"].includes(x.name)));
 need("same_foundation_git",I.foundation_metadata.sha==="8a865176625283648a8a20dd2411ed77670eb0a2"&&I.foundation_metadata.size===218799);
 return{schema:"p196-five-two-three-zero-composition-author-checks-v1",status:"PASS",checks_passed:checks.length,checks_failed:0,checks,types,argument_order:args,supplier_api:api,source_pin:pin(s),audit_pin:pin(a),native_acceptance:false,proof_engine_invocations:0,scalar_searches:0};
}
function verifyComposition(I,U,G){return verifyFiveTwoThreeZeroComposition(I,U,G,declarations,binderNames);}
