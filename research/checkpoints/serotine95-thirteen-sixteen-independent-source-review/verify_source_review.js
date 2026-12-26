// Pure saved-text review. Caller supplies immutable INPUT_MANIFEST records and the saved scalar result. No network, native process, binary read, or original acquisition.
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

function verifyThirteenSixteenCore(I,U,G,declarations,binderNames){
 const checks=[],add=(id,ok)=>checks.push({id,status:ok===true?"PASS":"FAIL"}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=t=>{const b=U.utf8encode(t),s=G.gitCreate(b.length);G.update(s,b);return{bytes:b.length,sha256:U.sha256(b),git_blob:G.finish(s)};};
 for(const[k,r]of Object.entries(I.records))add("actual_git_"+k,pin(r.content).git_blob===r.sha);
 const R=I.records,src=R.source.content,audit=R.audit.content,old=R.historical_source.content,ds=declarations(src),ods=declarations(old),by=Object.fromEntries(ds.map(d=>[d.name,d])),ob=Object.fromEntries(ods.map(d=>[d.name,d]));
 const pub=ds.filter(d=>!d.private),names=pub.map(d=>I.module+"."+d.name),ex=[...audit.matchAll(/^example\b/gm)],api=JSON.parse(R.historical_api.content),reuse=JSON.parse(R.historical_reuse.content),types={full_public_types:{},full_expanded_types:{},raw_public_types:{},raw_expanded_types:{}},args=["k","W","f","d","hk","hcanon","hW","hf","h0","h1","h2"];
 add("exact_current_pair",R.source.commit===I.pair&&R.audit.commit===I.pair);add("exact_imports",eq([...src.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal"]));add("audit_import",audit.startsWith("import "+I.module+"\n"));
 add("declaration_inventory",ds.length===37&&pub.length===2&&ex.length===2&&eq(names,I.endpoints));
 add("no_proof_escape",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(src.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
 for(let j=0;j<2;j++){const d=pub[j],m=ex[j],raw=audit.slice(m.index+7,audit.indexOf(":=",m.index+7)),n=names[j];types.full_public_types[n]=d.raw_type.trim();types.full_expanded_types[n]=raw.trim();types.raw_public_types[n]=d.raw_type;types.raw_expanded_types[n]=raw;add("full_raw_type_"+j,d.raw_type===raw);add("eleven_arguments_"+j,eq(binderNames(d.raw_type),args));add("full_audit_application_"+j,new RegExp("exact "+n.replace(/\./g,"\\.")+"\\s+"+args.join("\\s+")+"\\s*(?:#print|$)").test(audit));add("public_guard_"+j,d.raw_type.includes("(hk : "+(j+3)+" ≤ k)")&&d.raw_type.includes("(hW : 5 ≤ W)")&&d.raw_type.includes("(hf : f ≤ 1)")&&d.raw_type.includes("(hcanon : Canonical (orbit 196 k) d W)"));for(const[t,r]of[[1,"p"],[2,"q"],[3,"r"]])add("same_history_"+j+"_"+r,d.raw_type.includes("Canonical (orbit 196 (k-"+t+")) "+r+" W")&&d.raw_type.includes("carry (columnSum "+r+" W) W = 0"));add("retained_wrap_profile_"+j,["[6,18,4*f]","[3,9,2*f]","[1,9,10+f]","[0,1,0,f]","[0,1,1,0]"].every(x=>d.raw_type.includes(x)));}
 for(const k of Object.keys(types))add("historical_type_map_unchanged_"+k,k.startsWith("raw_")?Object.keys(types[k]).every(n=>api[k][n]+" "===types[k][n]):eq(types[k],api[k]));
 const h="growing_outer_at_most_ten",before=ob[h].text,after=by[h].text;
 add("whole_unique_helper_inverse",old.split(before).length===2&&src.split(after).length===2&&old.replace(before,after)===src&&src.replace(after,before)===old);
 add("all_declaration_signatures_unchanged",ds.every(d=>d.raw_type===ob[d.name]?.raw_type));add("all_other_proof_bytes_unchanged",ds.filter(d=>d.name!==h).every(d=>d.text===ob[d.name]?.text));add("full_audit_unchanged",audit===R.historical_audit.content);
 add("explicit_carry_atom_repair",after.includes("have ht : carry p 1 = p 0 / 10 := by\n    simp only [carry, Nat.add_zero]")&&after.includes("have he := next_column_overflow_outer p L ha.1 hg")&&after.endsWith("  omega"));
 const donorMaps=Object.fromEntries(Object.entries(I.donorMap).map(([c,k])=>[c,Object.fromEntries(declarations(R[k].content).map(d=>[d.name,d]))])),privateReuse=[];
 for(const r of reuse.exact_private_donors){const a=ob[r.name],d=donorMaps[r.commit]?.[r.name],body=a.text+"\n",p=pin(body);add("historical_private_donor_"+r.name,!!d&&a.text===d.text&&body===r.body&&p.sha256===r.body_pin.sha256&&p.git_blob===r.body_pin.git_blob_sha1);add("current_reuse_or_repair_"+r.name,r.name===h?by[r.name].raw_type===a.raw_type:by[r.name].text===a.text);privateReuse.push({name:r.name,commit:r.commit,path:r.path,body_pin:p,current_status:r.name===h?"EXPLICIT_CARRY_PROOF_REPAIR":"BYTE_IDENTICAL"});}
 const gd=declarations(R.global_source.content).find(d=>d.name==="actual196_outer_one_tail"),ac=JSON.parse(R.global_acceptance.content);
 add("accepted_global_signature",gd.raw_type.trim()===reuse.accepted_global.full_used_type.trim());add("accepted_global_source_receipt",pin(R.global_source.content).sha256===reuse.accepted_global.source.sha256&&ac.status==="STANDALONE_ACCEPTED_MODULE"&&ac.source_sha256===pin(R.global_source.content).sha256);add("accepted_global_axioms",eq(ac.observed_axioms[I.globalEndpoint],["Classical.choice","Quot.sound","propext"]));add("accepted_foundation_pin",pin(R.foundation.content).sha256===reuse.foundation.source.sha256);
 add("exact_carry_definition",R.foundation.content.includes("def carry (q : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | i + 1 => (q i + carry q i) / 10"));
 const prints=[...src.matchAll(/^#print axioms (.+)$/gm)];add("axiom_command_inventory",eq(prints.map(m=>m[1]),names)&&eq([...audit.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),names));add("axiom_commands_in_namespace",prints.every(m=>src.indexOf("namespace "+I.module)<m.index&&m.index<src.lastIndexOf("end "+I.module)));
 for(const opt of["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])add("unchanged_option_"+opt,src.includes("set_option "+opt)&&audit.includes("set_option "+opt)&&old.includes("set_option "+opt));
 add("same_r_global_call",pub[0].text.includes("(k-3) r W hcr hr0")&&pub[0].text.includes("have hbound := hglobal.1"));add("complete_local_wrap_cover",by.incoming_three_nine_two_bit.text.includes("p 1 = 9+5*b ∧ p 2 = 10+f-b")&&by.incoming_three_nine_two_bit.text.includes("b = carry p 2"));add("ordinary_decide_wrap_cells",by.retained_last_nine_wrap_cases.text.includes("NgCell 10 0 1 0 1 0")&&by.retained_last_nine_wrap_cases.text.includes("NgCell 11 0 1 2 1 0")&&by.retained_last_nine_wrap_cases.text.endsWith("  decide"));
 add("fourth_reuses_three_row_profile",pub[1].text.includes("actual196_thirteen_sixteen_three_predecessor_profile\n      k W f d (by omega) hcanon hW hf h0 h1 h2"));add("fourth_same_actual_time",pub[1].text.includes("actual_predecessor (k-3) W r (by omega) hcr hW")&&pub[1].text.includes("have htimeS : k-3-1 = k-4 := by omega"));add("fourth_width_and_cuts",["Canonical (orbit 196 (k-4)) s (W-1)","4 ≤ W-1","a = carry (columnSum s (W-1)) 2","b = carry (columnSum s (W-1)) 3","c = carry (columnSum s (W-1)) (W-1-3)","[10,8+9*a,2+f+9*b]","[0,1,a,b]","[1,a,b,c]"].every(x=>pub[1].raw_type.includes(x)));
 add("nine_new_scalar_checks",I.scalarResult.status==="PASS"&&I.scalarResult.assignments===1240&&I.scalarResult.results.length===9&&I.scalarResult.retained_wrap_cells.every(r=>r.holds));
 const currentApi=JSON.parse(R.current_api.content),delta=JSON.parse(R.current_delta.content);
 add("current_author_paired_api",currentApi.source_packet_commit===I.pair&&currentApi.source.commit===I.pair&&currentApi.audit.commit===I.pair&&currentApi.native_acceptance===false);
 for(const k of Object.keys(types))add("current_complete_map_"+k,k.startsWith("raw_")?Object.keys(types[k]).every(n=>currentApi[k][n]+" "===types[k][n]):eq(currentApi[k],types[k]));
 for(const k of["source","audit"]){const q=pin(R[k].content),a=currentApi[k];add("current_author_pins_"+k,a.path===R[k].path&&a.bytes===q.bytes&&a.sha256===q.sha256&&(a.git_blob_sha1||a.git_blob)===q.git_blob);}
 add("author_patch_actual_inverse",delta.patches.length===1&&delta.patches[0].before===before+"\n"&&delta.patches[0].after===after+"\n"&&delta.source_byte_delta===-58&&pin(src).bytes-pin(old).bytes===-58);
 return{schema:"p196-thirteen-sixteen-independent-source-checks-v1",status:checks.every(c=>c.status==="PASS")?"PASS":"FAIL",checks_passed:checks.filter(c=>c.status==="PASS").length,checks_failed:checks.filter(c=>c.status==="FAIL").length,checks,types,privateReuse,argument_order:args,helper_delta:{before,after},source_pin:pin(src),audit_pin:pin(audit),native_acceptance:false};
}
function checkNewThirteenSixteenScalars(){
 const ng=(x,l,h,y,a,b)=>x<=18&&a<=1&&b<=1&&a===Math.floor((x+l)/10)&&h===Math.floor((x+b)/10)&&y+10*(a+h)===2*x+l+b;
 const specs=[
 ["ng_0_1_sixteen",[19,2,2],(x,a,h)=>ng(x,0,1,16,a,h),(x,a,h)=>x===18&&a===1&&h===0],
 ["ng_1_0_one_nine_bit",[19,2,2,2],(x,a,h,f)=>ng(x,1,0,1+9*f,a,h),(x,a,h,f)=>x===4*f&&a===0&&h===f],
 ["ng_0_0_four_bit",[19,2,2,2],(x,a,h,f)=>ng(x,0,0,4*f,a,h),(x,a,h,f)=>x===2*f&&a===0&&h===0],
 ["ng_bit_one_two_bit",[19,2,2,2,2],(x,a,h,b,f)=>ng(x,b,1,2*f,a,h),(x,a,h,b,f)=>x===10+f-b&&a===1&&h===b],
 ["growing_six_second_eighteen_impossible",[10,2],(x,h)=>(x+1)%10+(15+h)%10===18,()=>false],
 ["growing_three_second_nine",[19,2,2],(x,z,h)=>z===Math.floor((x+h)/10)&&(x+1)%10+(12+z)%10===9,(x,z,h)=>x===6+9*z&&Math.floor((x+1)/10)===z],
 ["growing_three_third_small_impossible",[10,2,2,2],(x,z,h,f)=>(x+z)%10+(6+9*z+h)%10===2*f,()=>false],
 ["growing_one_second_nine",[19,2,2],(x,a,b)=>a===Math.floor((x+b)/10)&&(x+1)%10+(10+a)%10===9,(x,a,b)=>x===8+9*a&&Math.floor((x+1)/10)===a],
 ["growing_one_third_ten_bit",[19,2,2,2,2],(x,a,b,c,f)=>b===Math.floor((x+c)/10)&&(x+a)%10+(8+9*a+b)%10===10+f,(x,a,b,c,f)=>x===2+f+9*b&&Math.floor((x+a)/10)===b]
 ];
 const results=specs.map(([name,ranges,pre,post])=>{
  let assignments=0;const solutions=[],failures=[];
  function walk(v){if(v.length===ranges.length){assignments++;if(pre(...v)){solutions.push(v);if(!post(...v))failures.push(v);}return;}for(let n=0;n<ranges[v.length];n++)walk(v.concat(n));}
  walk([]);return{name,ranges,domain:ranges[0]===10?"All x modulo-ten residue classes; x occurs only inside a remainder.":"All bounded x<=18 and all stated bits.",assignments,premise_solutions:solutions.length,solutions,counterexamples:failures,status:failures.length?"FAIL":"PASS"};
 });
 const wrap=[[9,0,1,9,0,1],[10,0,1,0,1,0],[9,0,1,9,0,1],[11,0,1,2,1,0]].map(args=>({args,holds:ng(...args)}));
 return{schema:"p196-thirteen-sixteen-independent-scalar-diagnostics-v1",status:results.every(r=>r.status==="PASS")&&wrap.every(r=>r.holds)?"PASS":"FAIL",assignments:results.reduce((a,r)=>a+r.assignments,0),results,retained_wrap_cells:wrap,native_acceptance:false,scope:"Nine new scalar implications only; no original orbit, whole-word or native execution."};
}
function reviewThirteenSixteen(I,U,G){return verifyThirteenSixteenCore(I,U,G,declarations,binderNames);}
