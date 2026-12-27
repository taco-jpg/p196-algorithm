function verifyZeroBitTransportsPeer(I){
 const O=JSON.parse(I.original_input_text),U=Function(O.utility_factory)(),P=Function(O.parser+"\nreturn {maskComments,lex,declaration,parseExpression,flattenRight};")();
 const old=Object.fromEntries(O.files.map(f=>[f.role,f])),files=Object.fromEntries(I.selected_files.map(f=>[f.role,f])),api=JSON.parse(files.api.body),cl=JSON.parse(files.closure.body),ct=JSON.parse(files.contract.body);
 const checks=[],ck=(name,ok)=>checks.push({name,passed:!!ok}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),id=s=>U.rawIdentity(U.utf8Encode(s)),pin=(s,p)=>id(s).computed_git_blob===p,im=s=>[...P.maskComments(s).matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]);
 ck("original complete input preserved",pin(I.original_input_text,"1c1353145551c849f24b2950157432e946a6025f"));
 ck("original author index preserved",pin(I.original_index_text,"9d575ec36400d02bd102e7af6b6917deb3e7d5e9"));
 ck("normalized first selected",pin(files.first_source.body,"885a898e14b1b7fcb0216c70e3da2270712c9441"));ck("normalized second selected",pin(files.second_source.body,"b3dc800b43479836f22c9e1a799883470613d0b1"));
 ck("old first literal",pin(old.first_source.body,"ac4f6d9e541448877fdd5bcc5d01217e59814155"));ck("old second literal",pin(old.second_source.body,"045310d26964cd62941f62814241dea52fadc260"));
 ck("first audit exact and unchanged",pin(files.first_audit.body,"ca1ecaa46d6d060ce5df688f0ce76f1740fce97a")&&files.first_audit.body===old.first_audit.body);
 ck("second audit exact and unchanged",pin(files.second_audit.body,"27a78e218a666aaa4998285c69a3cebdf6a6e822")&&files.second_audit.body===old.second_audit.body);
 for(const f of I.selected_files){const h=id(f.body);ck("selected file identity "+f.role,h.bytes===f.bytes&&h.sha256===f.sha256&&h.computed_git_blob===(f.git_blob||f.computed_git_blob));}
 ck("seven complete current source/interface files",I.selected_files.length===7);
 const sourceMap={...O.sources};for(const e of api.endpoints)sourceMap[e.module]=files[e.role+"_source"].body;
 const expectedProfiles=[
 {role:"first",name:"five_two_three_twelve_nine_eight_incoming_profile",target:[5,2,3,12,9,8],coefficients:[2,11,1,6,4,14],low:[0,0,1,0,0,0,1],high:[0,1,0,0,0,1,0],cells:[3,4,5]},
 {role:"second",name:"two_eleven_one_six_four_fourteen_incoming_profile",target:[2,11,1,6,4,14],coefficients:[1,5,10,12,11,16],low:[0,0,0,1,1,1,1],high:[0,0,1,1,1,1,1],cells:[2,3,4,5]}];
 let normalizationStages=0,normalizationCommands=0;
 const decls={};
 for(const f of expectedProfiles){
  const src=files[f.role+"_source"].body,audit=files[f.role+"_audit"].body,e=api.endpoints.find(e=>e.role===f.role),d=P.declaration(src,f.name),before=P.declaration(old[f.role+"_source"].body,f.name);decls[f.role]=d;
  const args=[{name:"u",type:"Nat → Nat"},{name:"t",type:"Nat → Nat"},{name:"U",type:"Nat"},{name:"T",type:"Nat"},{name:"hu",type:"Admissible U u"},{name:"hWidth",type:"nextWidth u U = T"},{name:"hEdge",type:"∀ i, i < T → nextColumns u U i = t i"},{name:"hT",type:"6 ≤ T"},{name:"hHead",type:"[t 0,t 1,t 2,t 3,t 4,t 5] = ["+f.target.join(",")+"]"}];
  ck(f.role+" exact full9",d.arguments.length===9&&eq(d.arguments,args));
  ck(f.role+" complete public header unchanged",d.header===before.header);
  ck(f.role+" exact six-result conjunction",P.flattenRight(P.parseExpression(d.result).root,"∧").length===6);
  ck(f.role+" no extra edge/age/clock caller",!d.arguments.some(a=>/\b(Canonical|orbit|hG|hNG)\b/.test(a.type))&&d.arguments.filter(a=>a.type.includes("∀ i")).length===1);
  ck(f.role+" exact result profiles",eq(e.target,f.target)&&eq(e.coefficients,f.coefficients)&&eq(e.low,f.low)&&eq(e.high,f.high));
  ck(f.role+" full API source statement",e.full_header===d.header&&e.result===d.result&&eq(e.arguments,d.arguments)&&e.arity===9);
  ck(f.role+" audit full statement once",audit.split(d.header.replace("theorem "+f.name,"example")+" :=").length===2&&e.full_example_header===d.header.replace("theorem "+f.name,"example"));
  ck(f.role+" audit all9 invocation",audit.includes(f.name+" u t U T hu hWidth hEdge hT hHead"));
  ck(f.role+" source/audit identity",eq(id(src),e.source)&&eq(id(audit),e.audit));
  ck(f.role+" exact axioms requests",src.includes("#print axioms "+f.name)&&audit.includes("#print axioms "+e.qualified_name));
  ck(f.role+" no new axioms/placeholders",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(P.maskComments(src)));
  ck(f.role+" one public declaration",eq(src.match(/^theorem\s+\S+/gm),["theorem "+f.name]));
  ck(f.role+" options unchanged",eq(src.match(/^set_option .+$/gm),old[f.role+"_source"].body.match(/^set_option .+$/gm)));
  let forward=old[f.role+"_source"].body;const steps=[];
  for(const j of f.cells){
   const anchor="    same_nongrowing_cell_balance u U "+j+" hu (by omega) hNG\n";
   const block="  change carry u "+(j+1)+" = (u "+j+" + carry u "+j+") / 10 at hLow"+(j+1)+"\n"+"  change carry u (U-"+j+") = (u "+j+" + carry u (U-"+(j+1)+")) / 10 at hHigh"+j+"\n"+"  change nextColumns u U "+j+" + 10 * (carry u "+(j+1)+" + carry u (U-"+j+")) =\n"+"    2 * u "+j+" + carry u "+j+" + carry u (U-"+(j+1)+") at hEmit"+j+"\n";
   ck(f.role+" normalization anchor unique "+j,forward.split(anchor).length===2);
   const offset=forward.indexOf(anchor)+anchor.length;steps.push({offset,block});forward=forward.slice(0,offset)+block+forward.slice(offset);normalizationStages++;normalizationCommands+=3;
   ck(f.role+" complete literal normalized site "+j,d.proof.includes(anchor+block));
   ck(f.role+" actual input bounds cell"+j,d.proof.includes("have b"+j+" := hu.2.2.1 "+j+" (by omega)")&&d.proof.includes("have bL"+(j+1)+" := carry_bounded u U hu.2.2.1 "+(j+1)+" (by omega)")&&d.proof.includes("have bH"+(j+1)+" := carry_bounded u U hu.2.2.1 (U-"+(j+1)+") (Nat.sub_le U "+(j+1)+")"));
   ck(f.role+" actual low/high rewrites cell"+j,d.proof.includes("rw [hL"+j+"] at hLow"+(j+1)+" hEmit"+j)&&d.proof.includes("rw [hH"+j+"] at hHigh"+j+" hEmit"+j));
   ck(f.role+" actual output rewrite cell"+j,d.proof.includes("rw [hOut"+j+"] at hEmit"+j));
  }
  ck(f.role+" whole source only expected insertions",forward===src);
  let back=src;for(const st of steps.reverse()){if(back.slice(st.offset,st.offset+st.block.length)!==st.block)throw Error("Normalization inverse");back=back.slice(0,st.offset)+back.slice(st.offset+st.block.length);}
  ck(f.role+" whole exact normalization inverse",back===old[f.role+"_source"].body);
  for(let j=0;j<6;j++){
   ck(f.role+" fixed physical low recurrence "+j,Math.floor((f.coefficients[j]+f.low[j])/10)===f.low[j+1]);
   ck(f.role+" fixed physical reflected recurrence "+j,Math.floor((f.coefficients[j]+f.high[j+1])/10)===f.high[j]);
   ck(f.role+" fixed physical emission "+j,f.target[j]+10*(f.low[j+1]+f.high[j])===2*f.coefficients[j]+f.low[j]+f.high[j+1]);
  }
 }
 ck("seven normalization stages/twenty-one commands",normalizationStages===7&&normalizationCommands===21);


 const F=O.sources["P196.Foundations.LychrelDigitSums"],T=O.sources["P196.Actual196NongrowthAdjacency.ZeroGapFiveLeadingSelectedTripleIncoming"];
 ck("accepted Foundation exact",pin(F,"8a865176625283648a8a20dd2411ed77670eb0a2"));ck("public triple supplier exact",pin(T,"aba7fafec1e6aa64aa35cb1242b0c9f38fea5ade"));ck("whole clock donor exact",pin(O.clock_donor,"5207a3b59edc247497c92b80195729de356335ed"));
 ck("first import only triple classifier",eq(im(files.first_source.body),["P196.Actual196NongrowthAdjacency.ZeroGapFiveLeadingSelectedTripleIncoming"]));
 ck("second import only Foundation",eq(im(files.second_source.body),["P196.Foundations.LychrelDigitSums"]));
 ck("one first/five-plus-one second private declarations",files.first_source.body.match(/^private theorem\s+\S+/gm).length===1&&files.second_source.body.match(/^private theorem\s+\S+/gm).length===6);
 const triple=P.declaration(T,"five_leading_selected_triples_nongrowing");
 ck("public triple full9 interface",triple.arguments.length===9&&triple.arguments[5].type==="nextWidth u U = T"&&triple.arguments[6].type==="∀ i, i < T → nextColumns u U i = t i");
 ck("first invokes full physical triple supplier",decls.first.proof.includes("five_leading_selected_triples_nongrowing\n    u t U T hu hWidth hEdge (by omega) ⟨h0, Or.inl ⟨h1,h2⟩⟩"));
 ck("first inherits actual width and nongrowth",decls.first.proof.includes("have hUT := hOld.2.1\n  have hNG := hOld.2.2.1\n  have hUSix : 6 ≤ U := by omega"));
 ck("first selects all three original alternatives",decls.first.proof.includes("rcases hTrip with hA | hB | hC\n    · exact hA.2.2")&&decls.first.proof.includes("have hx := hB.1\n      omega")&&decls.first.proof.includes("have hx := hC.1\n      omega"));
 ck("first retains all three vector concatenations",decls.first.proof.includes("xs ++ [u 3,u 4,u 5]")&&decls.first.proof.includes("xs ++ [carry u 4,carry u 5,carry u 6]")&&decls.first.proof.includes("xs ++ [carry u (U-4),carry u (U-5),carry u (U-6)]"));
 const sp=decls.second.proof;
 ck("second derives U5 before clock decision",sp.includes("have hUFive : 5 ≤ U := by\n    have hCap : nextWidth u U ≤ U+1 := by\n      unfold nextWidth\n      split <;> omega\n    omega")&&sp.indexOf("have hUFive")<sp.indexOf("have hNG"));
 for(let j=0;j<3;j++)ck("second actual target join "+j,sp.includes("(hEdge "+j+" (by omega)).trans h"+j));
 ck("second G contradiction bounded actual terminal carry",sp.includes("by_cases hz : carry u U = 0")&&sp.includes("have bG := carry_bounded u U hu.2.2.1 U (Nat.le_refl U)")&&sp.includes("have hG : carry u U = 1 := by omega"));
 ck("second literal G head applies on SAME u",sp.includes("obtain ⟨hu0,hu1⟩ := growing_two_eleven_head\n        u U hu (by omega) hG hOut0 hOut1"));
 ck("second delayed third has actual cut bound",sp.includes("have bH2 := carry_bounded u U hu.2.2.1 (U-2) (Nat.sub_le U 2)"));
 ck("second exact growing third emission normalized",sp.includes("change nextColumns u U 2 =\n        (u 2 + carry u 2) % 10 + (u 1 + carry u (U-2)) % 10 at hEmit2\n      rw [hOut2,hu1] at hEmit2\n      omega"));
 ck("growing second18 forces delayed third at least8",18%10===8&&19%10===9&&8>1);
 ck("NG then derives exact same width and U6",sp.includes("have hUT : U = T := by simpa only [nextWidth,if_pos hNG] using hWidth\n  have hUSix : 6 ≤ U := by omega"));
 ck("second literal NG head supplies actual cuts",sp.includes("nongrowing_two_eleven_head u U hu (by omega) hNG hOut0 hOut1"));
 ck("no imported two-edge public theorem call",!sp.includes("two_incoming_two_eleven_clock"));
 const publicClock=P.declaration(O.clock_donor,"two_incoming_two_eleven_clock");
 ck("public clock really needs earlier row and edge",publicClock.arguments.some(x=>x.name==="hv")&&publicClock.arguments.some(x=>x.name==="hvq")&&publicClock.arguments.some(x=>x.name==="hq"));
 ck("clock boundary documented",api.clock_public_boundary.public_headers.includes(publicClock.header)&&api.clock_public_boundary.source.computed_git_blob==="5207a3b59edc247497c92b80195729de356335ed");
 ck("six helper declarations/seven copied occurrences",O.inverse.literal_helper_copies.length===6&&O.inverse.helper_copy_occurrences===7);
 let occurrences=0;
 for(const h of O.inverse.literal_helper_copies){
  const donor=h.source==="5207a3b59edc247497c92b80195729de356335ed"?O.clock_donor:T;
  ck("complete helper donor "+h.name,P.declaration(donor,h.name).body===h.body&&donor.slice(h.donor_offset,h.donor_offset+h.body.length)===h.body&&eq(id(h.body),h.identity));
  for(const role of h.target_roles){const src=files[role+"_source"].body;occurrences++;ck("complete unchanged helper "+role+"/"+h.name,P.declaration(src,h.name).body===h.body&&src.slice(h.target_offsets[role],h.target_offsets[role]+h.body.length)===h.body);}
 }
 ck("exact seven helper occurrences",occurrences===7);
 const cellRows=I.analytic_cells;
 ck("only the seven stated new cells",eq(cellRows.map(x=>x.name),["first_cell3","first_cell4","first_cell5","second_cell2","second_cell3","second_cell4","second_cell5"]));
 for(const c of cellRows){
  const affine=c.target+10*c.highBefore-c.lowBefore,high=affine%2,base=(affine-high)/2;
  ck("parity fixes actual reflected bit "+c.name,high===c.highAfter);
  const cases=[0,1].map(low=>({x:base+5*low,low,high})).filter(z=>z.x>=0&&z.x<=18&&Math.floor((z.x+c.lowBefore)/10)===z.low&&Math.floor((z.x+z.high)/10)===c.highBefore);
  ck("quotients fix stated cell "+c.name,eq(cases,[{x:c.x,low:c.lowAfter,high:c.highAfter}]));
 }
 ck("no new profile or orbit search",I.review_scope.profile_searches===0&&I.review_scope.orbit_computations===0);


 const S=JSON.parse(I.successor_input_text),X=JSON.parse(I.successor_index_text),savedChecks=JSON.parse(I.successor_checks_text);
 ck("complete selected author input exact",pin(I.successor_input_text,"5448320848a1df2751ee16384944f6dd33cd49ec"));
 ck("complete selected author index exact",pin(I.successor_index_text,"04c556b58d0a140a89742954bfc9fd70507b29ef"));
 ck("complete author verifier exact",pin(I.successor_verifier_text,"2ca349aba88e9b48bf731320451a950002e24bda"));
 ck("complete author293 checks exact",pin(I.successor_checks_text,"12c8bbaa1783e3fb1a363b5f9db300a28071ea05")&&savedChecks.passed===293&&savedChecks.total===293&&savedChecks.failed.length===0);
 ck("selected file projection literal",eq(I.selected_files,S.files));
 ck("same parser byte utility and clock donor",S.parser===O.parser&&S.utility_factory===O.utility_factory&&S.clock_donor===O.clock_donor);
 ck("source map only the two selected source replacements",eq(S.sources,sourceMap));
 ck("Foundation/triple/old helper sources unchanged",Object.entries(O.sources).filter(([m])=>!api.endpoints.some(e=>e.module===m)).every(([m,s])=>S.sources[m]===s));
 const edges=[],rows=new Map(cl.rows.map(r=>[r.module,r]));
 ck("exact six-node closure map",rows.size===6&&Object.keys(sourceMap).length===6&&cl.nodes===6);
 for(const[m,s]of Object.entries(sourceMap)){
  const r=rows.get(m),h=id(s);
  ck("complete closure source identity "+m,!!r&&r.bytes===h.bytes&&r.computed_git_blob===h.computed_git_blob&&r.sha256===h.sha256);
  ck("literal actual imports "+m,eq(r.imports,im(s)));
  for(const n of im(s)){ck("closed import "+m+" -> "+n,n==="Std"||typeof sourceMap[n]==="string");if(sourceMap[n])edges.push({from:m,to:n});}
 }
 ck("exact six project edges",edges.length===6&&cl.edges===6&&eq(edges,cl.project_edges));
 const visited=new Set(),active=new Set();
 function visit(m){if(active.has(m))throw Error("Cyclic project source");if(visited.has(m))return;active.add(m);for(const n of im(sourceMap[m]))if(sourceMap[n])visit(n);active.delete(m);visited.add(m);}
 for(const e of api.endpoints)visit(e.module);
 ck("all and only reachable project nodes",visited.size===6&&Object.keys(sourceMap).every(m=>visited.has(m)));
 ck("all six modules in topological list once",cl.topological_modules.length===6&&new Set(cl.topological_modules).size===6&&cl.topological_modules.every(m=>visited.has(m)));
 for(const e of edges)ck("topological edge "+e.from+" -> "+e.to,cl.topological_modules.indexOf(e.to)<cl.topological_modules.indexOf(e.from));
 ck("Clock donor provenance only",!rows.has(cl.provenance_only_donor.module)&&cl.provenance_only_donor.is_project_import===false&&cl.provenance_only_donor.computed_git_blob===id(O.clock_donor).computed_git_blob);
 ck("scope exact across interface contract index",eq(api.scope,ct.scope)&&eq(X.scope,api.scope)&&eq(api.scope,{new_modules:2,full_endpoints:2,arities:[9,9],explicit_arguments:18,source_nodes:6,project_edges:6,actual_compositions:0,fixed_profile_rows:2,fixed_cells:12}));
 const inv=S.inverse,H=inv.historical_creation;
 ck("complete historical journal preserved",eq(H,O.inverse));
 ck("complete selected journal exact",pin(JSON.stringify(inv,null,2)+"\n","2cb23bd258bf5d6244b4ecea8581fea5d5297f64"));
 const pairs=[...H.creation_pairs,...H.correspondence_pairs,...inv.successor_pairs];
 ck("sixteen complete inverse pairs",H.creation_pairs.length===7&&H.correspondence_pairs.length===2&&inv.successor_pairs.length===7&&pairs.length===16);
 let stages=0,sourceInsertions=0,unchanged=0;
 for(let pnum=0;pnum<pairs.length;pnum++){
  const p=pairs[pnum],name=pnum+":"+p.name;let s=p.before;
  ck("pair before identity "+name,eq(id(s),p.before_identity));
  for(let n=0;n<p.stages.length;n++){
   const t=p.stages[n];ck("forward exact deleted span "+name+":"+n,Number.isSafeInteger(t.offset)&&t.offset>=0&&s.slice(t.offset,t.offset+t.deleted.length)===t.deleted);
   s=s.slice(0,t.offset)+t.inserted+s.slice(t.offset+t.deleted.length);stages++;
  }
  ck("whole forward exact "+name,s===p.after&&eq(id(s),p.after_identity));
  for(let n=p.stages.length-1;n>=0;n--){
   const t=p.stages[n];ck("reverse exact inserted span "+name+":"+n,s.slice(t.offset,t.offset+t.inserted.length)===t.inserted);
   s=s.slice(0,t.offset)+t.deleted+s.slice(t.offset+t.inserted.length);
  }
  ck("whole inverse exact "+name,s===p.before);
 }
 ck("eighteen exact journal stages",stages===18);
 for(const p of inv.successor_pairs){
  ck("whole before and after selected file "+p.name,p.before===old[p.name].body&&p.after===files[p.name].body&&p.path===files[p.name].path&&p.historical_path===old[p.name].path);
  if(p.name.endsWith("_source")){sourceInsertions+=p.stages.length;ck("only inserted normalization "+p.name,p.stages.every(t=>t.deleted===""&&t.inserted.startsWith("  change carry u ")));}
  if(!p.stages.length){unchanged++;ck("unchanged complete pair "+p.name,p.before===p.after);}
 }
 ck("seven normalization spans and three literal files",sourceInsertions===7&&unchanged===3);
 const oldApi=JSON.parse(old.api.body),oldClosure=JSON.parse(old.closure.body);
 for(const e of oldApi.endpoints)e.source=id(files[e.role+"_source"].body);
 ck("API only two selected source identity updates",eq(oldApi,api));
 for(const e of api.endpoints)Object.assign(oldClosure.rows.find(r=>r.module===e.module),id(files[e.role+"_source"].body));
 ck("closure only two selected source identity updates",eq(oldClosure,cl));
 ck("unchanged first/second audits and contract",["first_audit","second_audit","contract"].every(r=>old[r].body===files[r].body));
 ck("inverse source finding remains preventive",inv.finding.type==="PREVENTATIVE_ELABORATION_NORMALIZATION"&&inv.finding.observed_compiler_failure===false&&inv.source_math_headers_and_audits_changed===false&&inv.native_executed===false);
 ck("normalization counts full",eq(inv.counts,{historical_pairs:9,successor_pairs:7,total_pairs:16,historical_stages:9,successor_stages:9,total_stages:18,source_insertion_spans:7,change_commands:21,metadata_replacement_spans:2,unchanged_complete_files:3}));
 ck("selected inverse bound in index",X.inverse.git_blob===id(JSON.stringify(inv,null,2)+"\n").computed_git_blob&&eq(X.normalization.counts,inv.counts));
 const currentBodies={...Object.fromEntries(I.selected_files.map(f=>[f.role,f.body])),inverse:JSON.stringify(inv,null,2)+"\n",verifier:I.successor_verifier_text,input:I.successor_input_text,checks:I.successor_checks_text,review:I.successor_review_text};
 for(const [role,body]of Object.entries(currentBodies)){
  const item=X.publication_files.find(p=>p.role===role),h=id(body);
  ck("author publication exact "+role,!!item&&item.git_blob===h.computed_git_blob&&item.bytes===h.bytes&&item.sha256===h.sha256&&item.path.startsWith("research/checkpoints/serotine90-zero-gap-predecessor/zero-bit-bad-six-cell-transports-normalized/"));
 }
 ck("twelve author files and separate index",X.publication_files.length===12&&new Set(X.publication_files.map(p=>p.path)).size===12&&!X.publication_files.some(p=>p.path===X.index_path));
 ck("index source and audit pins",X.sources.first.git_blob===files.first_source.git_blob&&X.sources.second.git_blob===files.second_source.git_blob&&X.audits.first.git_blob===files.first_audit.git_blob&&X.audits.second.git_blob===files.second_audit.git_blob);
 ck("all metadata status source-only",X.status==="SOURCE_ONLY_UNCOMPILED"&&ct.status==="SOURCE_ONLY_UNCOMPILED"&&api.status==="SOURCE_ONLY_UNCOMPILED"&&cl.status==="SOURCE_ONLY");
 ck("all runtime authority and base null",X.native_execution===null&&X.runtime_admission===null&&X.base===null&&ct.native_execution===null&&ct.runtime_admission===null&&ct.base===null&&cl.native_admission===null&&cl.base===null);
 ck("original author packet explicit history",X.history.original_index==="9d575ec36400d02bd102e7af6b6917deb3e7d5e9"&&X.history.original_sources.first.git_blob===old.first_source.git_blob&&X.history.original_sources.second.git_blob===old.second_source.git_blob&&X.history.observed_compiler_failure===false);
 ck("reviewer contribution explicit",X.normalization.reported_by==="strip_states_review"&&I.reviewer_contribution.kind==="PREVENTATIVE_SOURCE_NORMALIZATION_RISK"&&I.reviewer_contribution.source_editor==="current_gaps"&&I.reviewer_contribution.measured_compiler_failure===false);
 ck("author293 reproduced exactly once before independent checker",I.author_reproduction.status==="EXACT"&&I.author_reproduction.executions===1&&I.author_reproduction.passed===293&&I.author_reproduction.total===293&&I.author_reproduction.verifier===X.author.verifier.git_blob&&I.author_reproduction.input===X.author.complete_input.git_blob&&I.author_reproduction.checks===X.author.checks.git_blob);
 ck("no unnecessary original author or sixth author rerun",I.author_reproduction.original_author_236_executions_here===0&&I.author_reproduction.sixth_bound_author_262_executions_here===0);
 ck("independent checker invokes no author executable",I.review_scope.author_execution_inside_peer===0);
 ck("no runtime/provider/ref scope",I.review_scope.lean_executions===0&&I.review_scope.provider_acquisitions===0&&I.review_scope.original_acquisitions===0&&I.review_scope.ref_changes===0&&I.review_scope.workflow_actions===0&&I.review_scope.actual_composition_claims===0);
 const failed=checks.filter(c=>!c.passed);
 return {schema:"p196-zero-bit-bad-six-cell-transports-independent-review-checks-v1",status:failed.length?"FAIL_SOURCE_CHECKS":"PASS_SOURCE_ONLY",passed:checks.length-failed.length,total:checks.length,failed,scope:api.scope,normalization:{source_spans:7,change_commands:21,kind:"PREVENTATIVE_ELABORATION_NORMALIZATION",observed_compiler_failure:false},inverse:{pairs:pairs.length,stages},author_reproduction:I.author_reproduction,checks,limitations:["Independent source/API, physical carry arithmetic and literal inverse review; not Lean execution.","Both public callers retain exactly nine explicit arguments and the full SAME physical edge.","Only the twelve displayed cells and seven symbolic low-bit alternatives were checked; no profile/orbit search or full-row realization.","Clock5207 helper provenance is preserved without a second-edge caller or a private imported constant.","The normalized successors remain uncompiled; the original source packets remain immutable.","The reviewer identified the normalization risk; current_gaps authored the exact seven insertion spans.","No actual196/original18 attachment, native admission, original/provider acquisition or workflow/ref action."]};
}
