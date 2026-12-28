function decls(t){const ms=[...t.matchAll(/^(private )?(theorem|def|abbrev|lemma) ([A-Za-z0-9_]+)/gm)];return ms.map((m,i)=>{const end=i+1<ms.length?ms[i+1].index:t.length;const block=t.slice(m.index,end).split(/^#print axioms/m)[0].replace(/\nend [^\n]*\n?$/,"");const split=block.indexOf(":=");const head=block.slice(0,split);let dep=0,colon=-1;for(let j=0;j<head.length;j++){if("([{".includes(head[j]))dep++;if(")]}".includes(head[j]))dep--;if(head[j]===":"&&dep===0)colon=j;}return {name:m[3],private:!!m[1],block,header:head,type:head.slice(colon+1).trim(),telescope:head.slice(m[0].length,colon),proof:block.slice(split+2)};});}
function strip(s){s=s.trim();while(s[0]==="("){let d=0,end=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(d===0){end=i;break;}}if(end!==s.length-1)break;s=s.slice(1,-1).trim();}return s;}function splitTop(s,sep){let d=0,a=[],last=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))d++;else if(")]}".includes(s[i]))d--;else if(d===0&&s.startsWith(sep,i)){a.push(s.slice(last,i).trim());last=i+sep.length;i+=sep.length-1;}}a.push(s.slice(last).trim());return a;}function args(t){let d=0,start=0,out=[];for(let i=0;i<t.length;i++){if(t[i]==="("){if(d===0)start=i+1;d++;}if(t[i]===")"){d--;if(d===0){const a=t.slice(start,i).match(/^\s*([^:]+):/);if(a)out.push(...a[1].trim().split(/\s+/));}}}return out;}
function existsTerm(s){s=strip(s);if(!s.startsWith("∃"))throw new Error("expected existential");let d=0;for(let i=1;i<s.length;i++){if("([{".includes(s[i]))d++;else if(")]}".includes(s[i]))d--;else if(s[i]===","&&d===0)return {binder:s.slice(1,i).trim(),body:s.slice(i+1).trim()};}throw new Error("missing existential comma");}
function telescopeBinders(t){let d=0,start=0,out=[];for(let i=0;i<t.length;i++){if(t[i]==="("){if(d===0)start=i+1;d++;}else if(t[i]===")"){d--;if(d===0){let s=t.slice(start,i),j=s.indexOf(":");out.push({names:s.slice(0,j).trim().split(/\s+/),type:s.slice(j+1).trim()});}}}return out;}
function compact(s){return strip(s).replace(/\s+/g,"");}
function returnShape(parent,child,leading,later){const pArrow=splitTop(strip(parent.type),"→"),cArrow=splitTop(strip(child.type),"→");const pp=splitTop(strip(pArrow.at(-1)),"∧"),cp=splitTop(strip(cArrow.at(-1)),"∧");const pl=splitTop(strip(pp[1]),"→"),cl=splitTop(strip(cp[1]),"→");const pj=existsTerm(pl.at(-1)),cj=existsTerm(cl.at(-1));const cw=splitTop(strip(cj.body),"∧"),pw=splitTop(strip(pj.body),"∧");const peGuard=splitTop(strip(pw[1]),"→"),ceGuard=splitTop(strip(cw[1]),"→");const pe=existsTerm(peGuard.at(-1)),ce=existsTerm(ceGuard.at(-1));const ca=splitTop(strip(ce.body),"∧");return {pArrow,cArrow,pp,cp,pl,cl,pj,cj,cw,pw,peGuard,ceGuard,pe,ce,ca};}
function reviewZeroFiniteLowerSource(F,H){
 const checks=[];const check=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const eq=(a,b)=>compact(a)===compact(b);
 const json=x=>JSON.parse(F[x]);
 const manifest=json("SOURCE_MANIFEST.json"), scope=json("SOURCE_SCOPE.json"), dep=json("DEPENDENCY_BINDINGS.json"), reuse=json("EXACT_REUSE_RECORDS.json"), same=json("SAME_WITNESS_BINDINGS.json");
 const sources=Object.keys(scope.source_files);
 for(const f of Object.keys(F)){const row=manifest.files.find(x=>x.path===f); if(row) check("whole-current-text:"+f,["bytes","sha256","git_blob_sha1","mode"].every(k=>H.fingerprint(F[f])[k]===row[k]));}
 for(const f of sources){check("scope-source-pin:"+f,JSON.stringify(H.fingerprint(F[f]))===JSON.stringify(scope.source_files[f]));check("no-proof-placeholder:"+f,!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(F[f]));}
 const gd=decls(F[sources[0]]),ga=decls(F[sources[1]]),ad=decls(F[sources[2]]),aa=decls(F[sources[3]]);
 const g=gd.filter(d=>!d.private&&d.name!=="LowerHeadTenReturn"),a=ad[0],aud=ga.concat(aa),pub=g.concat(a);
 check("four-public-endpoints",pub.length===4&&aud.length===4);
 for(let i=0;i<4;i++){
  check("source-arity:"+pub[i].name,args(pub[i].telescope).length===[10,11,31,50][i]);
  check("literal-arity:"+aud[i].name,args(aud[i].telescope).length===[10,11,31,50][i]);
  check("ordered-source-literal-arguments:"+pub[i].name,JSON.stringify(args(pub[i].telescope))===JSON.stringify(args(aud[i].telescope)));
  const namespace=i===3?"SeventeenOneU26OneLow111LowerReturn":"OneEightLow111LowerReturn";
  check("literal-direct-complete-application:"+pub[i].name,eq(aud[i].proof.split(/^end |^#check/m)[0],"by exact P196.Research."+namespace+"."+pub[i].name+" "+args(pub[i].telescope).join(" ")));
 }
 const gp=decls(F["reference/Parent/OneEightLow111Corridor.lean"]).at(-1),gap=decls(F["reference/Parent/OneEightLow111CorridorAudit.lean"]).at(-1),ap=decls(F["reference/Parent/SeventeenOneU26OneLow111Corridor.lean"]).at(-1),aap=decls(F["reference/Parent/SeventeenOneU26OneLow111CorridorAudit.lean"]).at(-1);
 const shapeSet={};
 for(const [label,p,c,leading,later] of [["generic-source",gp,g[2],0,0],["generic-literal",gap,ga[2],0,0],["actual-source",ap,a,12,5],["actual-literal",aap,aa[0],12,5]]){
  check(label+":whole-telescope-exact",p.telescope===c.telescope);
  const s=returnShape(p,c,leading,later);shapeSet[label]=s;
  check(label+":leading-arrow-count",s.pArrow.length===leading+1&&s.cArrow.length===leading+1);
  check(label+":all-leading-guards-exact",JSON.stringify(s.pArrow.slice(0,-1))===JSON.stringify(s.cArrow.slice(0,-1)));
  check(label+":whole-parent-retained",s.cp.length===2&&eq(s.cp[0],s.pArrow.at(-1)));
  check(label+":later-arrow-count",s.pl.length===later+1&&s.cl.length===later+1);
  check(label+":all-later-guards-exact",JSON.stringify(s.pl.slice(0,-1))===JSON.stringify(s.cl.slice(0,-1)));
  check(label+":same-j-binder",s.pj.binder==="j"&&s.cj.binder==="j");
  check(label+":whole-j-witness-exact",s.cw.length===2&&eq(s.cw[0],s.pj.body));
  check(label+":three-existing-phase-guards",s.peGuard.length===4&&s.ceGuard.length===4&&JSON.stringify(s.peGuard.slice(0,-1))===JSON.stringify(s.ceGuard.slice(0,-1)));
  check(label+":same-exit-binder",s.pe.binder==="exit"&&s.ce.binder==="exit");
  check(label+":whole-exit-witness-exact",s.ca.length===2&&eq(s.ca[0],s.pe.body));
 }
 const parentDefs=decls(F["reference/Parent/OneEightLow111Corridor.lean"]);
 const ports=parentDefs.find(d=>d.name==="OneEightLow111ExitPorts");
 const pAnd=splitTop(strip(ports.proof),"∧"), inner=splitTop(strip(pAnd[2]),"∧");
 check("ports-outer-projection-shape",pAnd.length===8);
 check("ports-room-projection",eq(inner[0],"i+2<W"));
 check("ports-ancestor-projection",eq(inner[2],"OneLow111AncestorRows P W (i+1) (U (i+1))"));
 const ancestorRows=parentDefs.find(d=>d.name==="OneLow111AncestorRows");
 const rows=splitTop(strip(ancestorRows.proof),"∨");
 check("all-four-ancestor-alternatives",rows.length===4);
 check("zero-ancestor-is-lower",eq(rows[0],"u=0 ∧ LowerMismatch P W k"));
 check("nonzero-ancestor-alternatives-retained",eq(rows[1],"u=1 ∧ Matched P W k 0")&&eq(rows[2],"u=4 ∧ Matched P W k 3")&&eq(rows[3],"u=9 ∧ Matched P W k 8"));
 const smallLiteralPorts=telescopeBinders(ga[1].telescope).find(x=>x.names.includes("ports")).type;
 const inheritedLiteralPorts=splitTop(strip(shapeSet["generic-literal"].pe.body),"∧")[4];
 check("generic11-whole-ports-literal-from-reviewed-parent",eq(smallLiteralPorts,inheritedLiteralPorts.replace(/\bexit\b/g,"i")));
 for(const label of ["generic-source","actual-source"]){const s=shapeSet[label];check(label+":exact-ports-projection",eq(splitTop(strip(s.pe.body),"∧")[4],"OneEightLow111ExitPorts P U W L exit"));check(label+":zero-only-new-guard",eq(s.ca[1],"U (exit+1)=0 → LowerHeadTenReturn P U W (exit+1)"));}
 const matched=decls(F["reference/Checked/NineMatchedAncestorPorts.lean"]).find(d=>d.name==="Matched"),phase=decls(F["reference/Checked/ActualAncestorPhaseClosure.lean"]),lower=phase.find(d=>d.name==="LowerMismatch"),step=phase.find(d=>d.name==="same_lower_ancestor_phase_step");
 check("checked-Matched-definition",eq(matched.proof,"A i = base + 9 * carry A (V - i) ∧ carry A (i + 1) = carry A (V - i)"));
 check("checked-LowerMismatch-definition",eq(lower.proof,"A i=9 ∧ carry A (i+1)=1 ∧ carry A (V-i)=0"));
 const ret=gd.find(d=>d.name==="LowerHeadTenReturn");
 const expectedReturn="∃ finish base, k<finish ∧ finish<W ∧ base≤8 ∧ Matched P W finish base ∧ U finish=base+10 ∧ (∀ s, k≤s → s<finish → LowerMismatch P W s ∧ (k<s → U s=9))";
 check("complete-return-definition",eq(ret.proof,expectedReturn));
 const expandedReturn=k=>"∃ finish base, "+k+"<finish ∧ finish<W ∧ base≤8 ∧ (P finish=base+9*carry P (W-finish) ∧ carry P (finish+1)=carry P (W-finish)) ∧ U finish=base+10 ∧ (∀ s, "+k+"≤s → s<finish → (P s=9 ∧ carry P (s+1)=1 ∧ carry P (W-s)=0) ∧ ("+k+"<s → U s=9))";
 check("generic10-complete-literal-result",eq(ga[0].type,expandedReturn("k")));
 check("generic11-complete-literal-result",eq(ga[1].type,expandedReturn("(i+1)")));
 for(const label of ["generic-literal","actual-literal"]){const extra=splitTop(strip(shapeSet[label].ca[1]),"→");check(label+":exact-zero-guard",extra.length===2&&eq(extra[0],"U (exit+1)=0"));check(label+":complete-return-expansion",eq(extra[1],expandedReturn("(exit+1)")));}
 const lb=telescopeBinders(ga[0].telescope).find(x=>x.names.includes("hLower"));
 check("generic10-expanded-lower-assumption",eq(lb.type,"P k=9 ∧ carry P (k+1)=1 ∧ carry P (W-k)=0"));
 const smallSrc=telescopeBinders(g[0].telescope),smallAudit=telescopeBinders(ga[0].telescope);
 check("generic10-every-other-parameter-exact",smallSrc.length===smallAudit.length&&smallSrc.slice(0,-1).every((b,i)=>JSON.stringify(b)===JSON.stringify(smallAudit[i])));
 const zeroSrc=telescopeBinders(g[1].telescope),zeroAudit=telescopeBinders(ga[1].telescope);
 check("generic11-every-other-parameter-exact",zeroSrc.length===zeroAudit.length&&zeroSrc.every((b,i)=>b.names.includes("ports")||JSON.stringify(b)===JSON.stringify(zeroAudit[i])));
 const room=gd.find(d=>d.name==="room_after_nonhead"),oldRoom=parentDefs.find(d=>d.name==="room_after_nonhead");
 check("whole-room-helper-copy",room.block.trim()===oldRoom.block.trim()&&room.block.trim()===reuse.private_whole_copy.complete_block);
 check("room-helper-exact-pin",JSON.stringify(H.fingerprint(room.block.trim()))===JSON.stringify(reuse.private_whole_copy.binding));
 check("whole-inherited-head-derivation",a.proof.includes(reuse.actual_head_derivation.complete_block)&&ap.proof.includes(reuse.actual_head_derivation.complete_block));
 check("head-derivation-exact-pin",JSON.stringify(H.fingerprint(reuse.actual_head_derivation.complete_block))===JSON.stringify(reuse.actual_head_derivation.binding));
 check("lower-step-whole-header",step.header.trim()===reuse.checked_step.complete_header);
 check("lower-step-ordered-api",JSON.stringify(args(step.telescope))===JSON.stringify(["A","P","V","i","hA","hi","hGrowA","hAP","hLower"]));
 check("exact-SAME-lower-step-application",g[0].proof.includes("same_lower_ancestor_phase_step\n          P U W j hP room hGrowP hPU lower"));
 check("strict-decreasing-fuel",g[0].proof.includes("have smaller : W-(j+1)<fuel := by omega")&&g[0].proof.includes("ih (W-(j+1)) smaller (j+1) rfl room nextLower"));
 check("checked-strongRecOn-interface-reused",g[0].proof.includes("induction fuel using Nat.strongRecOn with")&&g[0].proof.includes("| ind fuel ih =>")&&F["reference/Checked/OneTenEightSeventeenNinePhase.lean"].includes("induction fuel using Nat.strongRecOn with"));
 check("start-nine-not-assumed",g[0].proof.includes("by_cases atStart : s=j")&&g[0].proof.includes("by_cases atNext : s=j+1")&&g[0].proof.includes("simpa only [atNext] using nine"));
 check("zero-to-lower-exact-projection",gd.find(d=>d.name==="zero_exit_is_lower").proof.includes("ports.2.2.1.2.2.1"));
 check("room-is-derived",g[1].proof.includes("have strictRoom := ports.2.2.1.1")&&g[1].proof.includes("(zero_exit_is_lower P U W L i ports zero)"));
 for(const [label,d,meta] of [["generic",g[2],same.generic],["actual",a,same.actual]]){
  check(label+":exact-metadata-telescope",d.telescope===meta.exact_telescope);
  check(label+":complete-current-proof-metadata",d.proof.trim()===meta.proof);
  check(label+":same-existing-exit-used-once",(d.proof.match(/obtain ⟨exit,exitData⟩/g)||[]).length===1);
  check(label+":new-zero-result-only",(d.proof.match(/same_low111_zero_exit_lower_return/g)||[]).length===1&&d.proof.includes("exitData.2.2.2.2.1 zero"));
 }
 const native=json("reference/Checked/ANCESTOR_NATIVE.json");
 check("reused-step-source-native-binding",JSON.stringify(H.fingerprint(F["reference/Checked/ActualAncestorPhaseClosure.lean"]))===JSON.stringify(native.source));
 check("reused-three-saved-stages",native.stages.length===3&&native.stages.every(s=>s.returncode===0&&!s.timed_out&&JSON.stringify(s.object)===JSON.stringify(native.object)));
 check("reused-native-axioms",JSON.stringify(native.axioms.slice().sort())===JSON.stringify(["Classical.choice","Quot.sound","propext"].sort()));
 check("source-only-native-qualification",scope.status==="SOURCE_ONLY_UNCOMPILED"&&scope.native_runs===0&&scope.new_object===null&&!scope.control_approval&&!scope.source_acceptance&&scope.parent_native_pending===true);
 check("unchanged-actual-premise-count",scope.new_caller_premises===0&&scope.guards.leading===12&&scope.guards.later===5);
 check("current-parent-correction-not-silenced",scope.latest_dependency_phase.inherited_63f36_snapshot_preserved===true&&scope.latest_dependency_phase.changed_helpers_copied_here===false&&dep.first_native_status==="NOT_AUTHORIZED_OR_ATTEMPTED");
 const author=json("AUTHOR_DATA_REPORT.json");
 check("author-report-saved-only",author.checks?.length===153&&author.checks.every(x=>x.pass===true));
 check("no-expansion-alias-residue",aud.every(d=>!/(LowerHeadTenReturn|LowerMismatch|Matched|OneEightLow111ExitPorts|AncestorPhase|NineBoundary|FutureBoundary|OneLow111Rows|OneLow111AncestorRows)\b/.test(d.header)));
 const rootPeer=json("reference/Parent/ROOT_SOURCE_REVIEW.json");
 check("genuine-parent-exact-candidate",rootPeer.source.commit===scope.parent.commit&&rootPeer.status==="PASS_INDEPENDENT_SOURCE_REVIEW_NATIVE_PENDING");
 check("parent-source-proof-not-rerun",rootPeer.native_runs===0&&rootPeer.new_caller_premises===0&&rootPeer.same_selected_witness===true);
 return {schema:"p196-independent-zero-finite-lower-source-check-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY":"FAIL",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,author_suite_executions:0,lean_executions:0,native_executions:0};
}
