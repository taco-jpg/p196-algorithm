function verifyNextPorts51IndependentSource(files,H) {
 const checks=[]; const record=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),parse=p=>JSON.parse(files[p]);
 const pin=t=>H.fingerprint(t),text=p=>files["candidate/"+p];
 const manifest=parse("candidate/SOURCE_MANIFEST.json"),scope=parse("candidate/SOURCE_SCOPE.json");
 const descriptor=parse("CANDIDATE_DESCRIPTOR.json"),custody=parse("CUSTODY_EVIDENCE.json");
 const source=text("SeventeenOneU26OneReturn40NextPorts51.lean"),audit=text("SeventeenOneU26OneReturn40NextPorts51Audit.lean");
 const generic=text("generic/OneTenLow011High100NextPorts.lean"),gaudit=text("generic/OneTenLow011High100NextPortsAudit.lean");
 const parent=text("reference/ParentActual.lean"),paudit=text("reference/ParentActualAudit.lean"),pgeneric=text("reference/ParentGeneric.lean");
 const interfaces=parse("candidate/PUBLIC_INTERFACES.json"),preservation=parse("candidate/PARENT_CONCLUSION_PRESERVATION.json");
 const gn="same_one_ten_low011_high100_next_ports",an="same_u26_one_return40_next_ports51",pn="same_u26_one_return40_ten_nine50";
 function declaration(t,n) {
  const re=/^(?:private )?theorem ([A-Za-z0-9_]+)/gm;const all=[...t.matchAll(re)],i=all.findIndex(x=>x[1]===n);
  if(i<0)throw Error("Missing declaration "+n);return t.slice(all[i].index,i+1<all.length?all[i+1].index:t.length);
 }
 function parts(t,n) {
  const start=t.indexOf("theorem "+n),end=t.indexOf(":=",start);if(start<0||end<0)throw Error("Header "+n);
  const header=t.slice(start,end).trimEnd(),tail=header.slice(("theorem "+n).length);
  let depth=0,sep=-1;for(let i=0;i<tail.length;i++){const c=tail[i];if("([{".includes(c))depth++;else if(")]}".includes(c))depth--;else if(c===":"&&depth===0){sep=i;break;}}
  if(sep<0)throw Error("Telescope separator "+n);
  const telescope=tail.slice(0,sep).trimEnd(),goal=tail.slice(sep+1).trim(),args=[];let begin=-1;depth=0;
  for(let i=0;i<telescope.length;i++){const c=telescope[i];if("({".includes(c)){if(depth===0)begin=i+1;depth++;}else if(")}".includes(c)){depth--;if(depth===0){const group=telescope.slice(begin,i),colon=group.indexOf(":");if(colon>=0)args.push(...group.slice(0,colon).trim().split(/\s+/));}}}
  return {header,telescope,goal,args};
 }
 const g=parts(generic,gn),ga=parts(gaudit,"literal_"+gn),a=parts(source,an),aa=parts(audit,"literal_"+an),p=parts(parent,pn),pa=parts(paudit,"literal_"+pn);
 for(const row of manifest.rows){const expected={bytes:row.bytes,sha256:row.sha256,git_blob_sha1:row.git_blob_sha1,mode:row.mode};record("complete-candidate-body:"+row.path,same(pin(text(row.path)),expected));}
 for(const[k,v]of Object.entries(custody.checks))record("immutable-custody:"+k,v===true);
 record("current-candidate",descriptor.candidate.commit==="d10687772227f66c83b50c2f30c48aa94bb62234");
 record("current-source-only",scope.status==="SOURCE_ONLY_UNCOMPILED_TWO_COMPONENTS"&&scope.new_native_processes===0);
 record("no-invariant-or-admission",scope.uniform_invariant===false&&scope.branch_exclusion===false&&scope.canonical_pool_admission===false);
 record("generic-25-arguments",g.args.length===25&&same(g.args,interfaces.generic_arguments));
 record("actual-50-arguments",a.args.length===50&&same(a.args,interfaces.actual_arguments));
 record("actual-parent-telescope-exact",a.telescope===p.telescope&&same(a.args,p.args));
 record("generic-literal-full-type",g.telescope===ga.telescope&&g.goal===ga.goal);
 record("actual-literal-full-type",a.telescope===aa.telescope&&a.goal===aa.goal);
 for(const[k,v]of Object.entries({complete_generic_source_header:g.header,complete_generic_literal_audit_header:ga.header,complete_actual_source_header:a.header,complete_actual_literal_audit_header:aa.header}))record("interface-header:"+k,interfaces[k]===v);
 record("actual-parent-source-header",preservation.complete_parent_source_header===p.header);
 record("actual-parent-literal-header",preservation.complete_parent_literal_header===pa.header);
 function guarded(goal,count){const guards=[];for(let n=0;n<count;n++){const i=goal.indexOf("→");if(i<0)throw Error("Missing guard");guards.push(goal.slice(0,i).trim());goal=goal.slice(i+1).trim();}return {guards,body:goal};}
 const ag=guarded(a.goal,12),aag=guarded(aa.goal,12),pg=guarded(p.goal,12),pag=guarded(pa.goal,12);
 record("outer-twelve-guards-exact",same(ag.guards,pg.guards)&&same(aag.guards,pag.guards)&&scope.existing_returned_guards===12);
 record("whole-parent-source-conclusion",ag.body.includes(pg.body));
 record("whole-parent-literal-conclusion",aag.body.includes(pag.body));
 record("no-new-caller-premise",interfaces.new_caller_premises===0&&scope.new_caller_premises===0&&same(a.args,p.args));
 record("same-six-witness-names",same(a.args.slice(0,6),["A","P","U","V","W","L"]));
 const copies=parse("candidate/EXACT_PRIVATE_COPIES.json").copies;
 record("six-private-copies",copies.length===6);
 for(const c of copies){const body=declaration(generic,c.name),old=declaration(pgeneric,c.name);record("exact-checked-private:"+c.name,body===old&&same(pin(body),c.binding));}
 const delta=parse("candidate/DRAFT_PREPARATION_DELTA.json");let forward=text("history/GenericDraft2.lean.txt");
 for(const op of delta.operations){record("draft-forward-unique:"+op.id,forward.split(op.before).length===2);forward=forward.replace(op.before,op.after);}
 record("draft-complete-forward",forward===generic);let back=generic;
 for(const op of [...delta.operations].reverse()){record("draft-inverse-unique:"+op.id,back.split(op.after).length===2);back=back.replace(op.after,op.before);}
 record("draft-complete-inverse",back===text("history/GenericDraft2.lean.txt"));
 record("public-generic-draft-exact",declaration(generic,gn)===declaration(text("history/GenericDraft2.lean.txt"),gn));
 record("only-foundation-generic-import",same([...generic.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"]));
 record("exact-actual-two-imports",same([...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["SeventeenOneU26OneReturn40TenNine50","OneTenLow011High100NextPorts"]));
 for(const [name,body]of [["generic",generic],["actual",source],["generic-audit",gaudit],["actual-audit",audit]])record("no-admission-placeholder:"+name,!/\b(sorry|admit|native_decide|unsafe)\b|^\s*axiom\s/m.test(body));
 const parentCall="  have previous := P196.Research.SeventeenOneU26OneReturn40TenNine50."+pn+"\n    "+a.args.concat(["h28","h29","h31","hP31","h32","hQ32","h33","h35","hQ35","hQ36","hQ37","hQ40"]).join(" ")+"\n";
 record("exact-parent-50-plus12-call",source.split(parentCall).length===2);
 record("whole-parent-constructive-retention",source.includes("refine ⟨previous,?_⟩")&&source.includes("have current := previous.2 q4215 q4415 u4 q483 q4910"));
 record("five-late-guards",same(interfaces.late_conclusion_guards,["Q U L 42=15","Q U L 44=15","U 46=4","Q U L 48=3","Q U L 49=10"]));
 record("existing-five-guards-introduced",source.includes("intro q4215 q4415 u4 q483 q4910"));
 record("head-is-derived",source.includes("have head := folded_emission_overflow A V 0 hA.1 hGrowA")&&source.includes("have hP0 : P 0=10 := by")&&!a.args.includes("hP0"));
 const call="P U W L 50 hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR hi ps pl51\n    ul51 tl51 rl51 uh51 th51 rh51";
 record("generic-all-25-call",source.includes(call));
 record("same-parent-carry-projections",source.includes("⟨v51,_l53,_u4,_t9,_r9,_q9,ul51,tl51,rl51,uh51,th51,rh51,_pl50,ports⟩"));
 record("P-low-is-derived-from-ports",source.includes("have pl51 : carry P 51=P 50/10 := by")&&source.includes("⟨p1,_back,low0⟩ | ⟨p10,_back,low1⟩"));
 record("incoming-width-from-parent",source.includes("have hi : 50+1<W := by\n    rw [hWV]\n    exact Nat.lt_succ_of_le v51"));
 record("successor-room-returned",g.goal.startsWith("i+2<W ∧")&&generic.includes("room_after_nonhead P W (i+1) hP hi hP0 notHead"));
 record("head-equality-reflection",declaration(generic,"room_after_nonhead").includes("hP.2.2.2.1 j hj")&&declaration(generic,"room_after_nonhead").includes("rw [index,hhead] at reflection"));
 record("widths-derived-not-assumed",declaration(source,"successor_widths").includes("(hi : 52<W) : 52≤V ∧ 54≤L")&&source.includes("successor_widths V W L hWV hLW next.1"));
 record("generic-carry-free-bits-retained",["carry U (L-(i+2))≤1","carry (nextColumns U L) (L-(i+2))≤1","carry (nextColumns (nextColumns U L) L) (L-(i+2))≤1"].every(t=>g.goal.includes(t)));
 record("all-three-U-alternatives",["(U (i+1)=9 ∧","(U (i+1)=10 ∧","(U (i+1)=11 ∧"].every(t=>g.goal.includes(t)));
 record("U9-changed-P-ports",g.goal.includes("P (i+1)=8")&&g.goal.includes("P (i+1)=17"));
 record("U10-P9-or18-ports",g.goal.includes("P i=1 ∧ P (i+1)=9")&&g.goal.includes("P (i+1)=18"));
 record("U11-exact-P9-port",g.goal.includes("U (i+1)=11 ∧ P i=1 ∧ P (i+1)=9"));
 record("all-four-low-carry-equations",["carry U (i+2)=U (i+1)/10","carry (nextColumns U L) (i+2)=(nextColumns U L (i+1)+1)/10","carry (nextColumns (nextColumns U L) L) (i+2)=","carry P (i+2)=(P (i+1)+P i/10)/10"].every(t=>g.goal.includes(t)));
 record("scalar-range-and-moduli-explicit",declaration(generic,"one_ten_ports").includes("Nat.mod_eq_sub_mod z10")&&declaration(generic,"one_ten_upper").includes("Nat.mod_eq_of_lt small"));
 record("scalar-triple-equations-explicit",["t=u%10+(u+a)%10","r=(t+1)%10+(t+b)%10","q=(r+1)%10+(r+c)%10"].every(t=>declaration(generic,"triple_ports").includes(t)));
 record("scalar-triple-nine-ports",declaration(generic,"triple_ports").includes("u=9 ∧ t=9 ∧ r=9 ∧ q=9 ∧ a=1 ∧ b=0 ∧ c=0"));
 record("scalar-triple-ten-polynomial",declaration(generic,"triple_ports").includes("u=10 ∧ t=a ∧ r=1+2*a+b ∧ q=3+4*a+2*b+c"));
 record("scalar-triple-eleven-polynomial",declaration(generic,"triple_ports").includes("u=11 ∧ t=2+a ∧ r=5+2*a+b ∧ q=11+4*a+2*b+c"));
 record("generic-literal-exact-application",gaudit.includes("P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR hi hPi hPl hUl hTl hRl hUh hTh hRh"));
 record("actual-literal-exact-application",audit.includes("    "+a.args.join(" ")+"\n"));
 const pc=parse("candidate/reference/Parent_PUBLICATION_COMPLETE.json"),pr=parse("candidate/reference/Parent_LEAN_VERIFICATION.json"),pi=parse("candidate/reference/Parent_INPUT_BINDINGS.json"),pe=parse("candidate/reference/Parent_OBJECT_ENCODING.json"),ps=parse("candidate/reference/Parent_SOURCE_READBACK.json");
 record("exact-current-checked-parent",pc.candidate.commit==="4170c3f0dd4dbac34fdb5022e1c7b8dd733e7aee"&&pc.readback.commit==="efbb87b0a97ae67b4d2b0b84ab125c5ba6c49023");
 record("parent-six-stage-success",pr.status==="PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT"&&pr.stages.length===6&&pr.native_processes_started===6);
 record("parent-same-components",same(pc.components,pr.components));
 record("parent-source-report-input",pr.source_commit===pi.source_commit&&pr.source_commit===pc.source.commit&&pr.source_readback===pi.source_readback&&pr.source_readback===pc.source_readback.commit);
 record("parent-input-body-pin",same(pr.input_bindings,pin(text("reference/Parent_INPUT_BINDINGS.json"))));
 for(const [key,file]of [["generic_source","reference/ParentGeneric.lean"],["generic_audit","reference/ParentGenericAudit.lean"],["source","reference/ParentActual.lean"],["audit","reference/ParentActualAudit.lean"]])record("parent-source-bound:"+key,same(pin(text(file)),pi.sources[key].binding)&&same(pi.sources[key],pr.sources[key]));
 record("parent-readback-body",same(pin(text("reference/Parent_SOURCE_READBACK.json")),Object.fromEntries(Object.entries(pc.readback_file).filter(([k])=>k!=="path"))));
 record("parent-readback-candidate",ps.candidate.commit===pc.candidate.commit);
 for(let i=0;i<6;i++){const s=pr.stages[i],m=pi.component_order[Math.floor(i/3)];record("saved-parent-stage:"+i,s.module===m&&s.stage===["compile","official_replay","literal_audit"][i%3]&&s.returncode===0&&s.timed_out===false&&same(s.object,pc.components[m].object));}
 for(const o of pe.objects)record("parent-saved-object-carrier:"+o.module,same(o.raw_binding,pc.components[o.module].object)&&o.complete_decompression_roundtrip===true);
 record("saved-parent-cost-retained",scope.prior_column50_seconds===pc.all_column50_seconds&&pr.all_column50_seconds===pc.all_column50_seconds);
 const author=parse("candidate/AUTHOR_DATA_REPORT.json");
 record("author25-authenticated-not-rerun",author.passed===25&&author.failed===0&&author.checks.length===25&&author.checks.every(x=>x.pass)&&author.native_processes===0);
 record("historical-draft-qualification",scope.historical_draft_running_or_failed_parent_strings_are_only_creation_phase_snapshots===true);
 const strengthening=parse("candidate/AUTHOR_CHECKER_STRENGTHENING.json");
 record("author-selector-retention",strengthening.source_audits_unchanged===true&&strengthening.native_processes===0&&same(strengthening.author_report_bytes_unchanged,pin(text("AUTHOR_DATA_REPORT.json"))));
 return {schema:1,status:checks.every(x=>x.pass)?"PASS_CURRENT_INDEPENDENT_SOURCE_DATA":"FAILED_CURRENT_INDEPENDENT_SOURCE_DATA",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,author_suite_reruns:0,Lean_processes:0,finite_enumerations:0};
}
