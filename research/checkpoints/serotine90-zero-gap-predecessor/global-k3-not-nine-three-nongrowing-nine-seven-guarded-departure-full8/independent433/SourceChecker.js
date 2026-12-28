function reviewNineSevenSource433(I,U){
 const A=JSON.parse(I.author_input.body),P=A.pool,role=r=>P[A.roles[r]],body=r=>(I.current_sources?.[r]||role(r)).body;
 const out=[];const check=(id,f)=>{try{const v=f();out.push({id,pass:v===true,evidence:v===true?null:v});}catch(e){out.push({id,pass:false,error:String(e)});}};
 const ident=b=>U.rawIdentity(U.utf8Encode(b,33554432));
 const equal=(x,y)=>x.bytes===y.bytes&&x.computed_git_blob===y.computed_git_blob&&x.sha256===y.sha256;
 function splitDeclaration(s,name){
  const re=new RegExp("^(?:private )?theorem "+name+"\\b","m"),m=re.exec(s);if(!m)throw Error("missing "+name);
  const cut=s.indexOf(" := by",m.index);if(cut<0)throw Error("proof delimiter "+name);
  const text=s.slice(m.index+m[0].length,cut);let d=0,sep=-1;
  for(let k=0;k<text.length;k++){if("([{".includes(text[k]))d++;else if(")]}".includes(text[k]))d--;else if(text[k]===":"&&d===0){sep=k;break;}}
  if(sep<0)throw Error("type delimiter "+name);
  return {header:text.slice(0,sep).trim(),result:text.slice(sep+1).trim()};
 }
 function privateBody(s,name){
  const p=s.indexOf("private theorem "+name),e=s.indexOf("\n\n",p);
  if(p<0)throw Error("private "+name);
  return s.slice(p,e<0?s.length:e).trim();
 }
 function argumentCount(h){
  let count=0,d=0,p=-1;for(let k=0;k<h.length;k++){
   if(h[k]==="("){if(d===0)p=k+1;d++;}
   else if(h[k]===")"){d--;if(d===0){const b=h.slice(p,k);count+=b.slice(0,b.indexOf(":")).trim().split(/\s+/).length;}}
  }return count;
 }
 function auditExamples(s){
  const starts=Array.from(s.matchAll(/^example\b/gm),m=>m.index),items=[];
  for(let j=0;j<starts.length;j++){
   const end=j+1<starts.length?starts[j+1]:s.indexOf("\n#print",starts[j]),b=s.slice(starts[j],end);
   const proof=b.indexOf(" := by"),text=b.slice(7,proof);let d=0,sep=-1;
   for(let k=0;k<text.length;k++){if("([{".includes(text[k]))d++;else if(")]}".includes(text[k]))d--;else if(text[k]===":"&&d===0){sep=k;break;}}
   items.push({header:text.slice(0,sep).trim(),result:text.slice(sep+1).trim(),proof:b.slice(proof+6).trim()});
  }return items;
 }
 const s=body("source"),a=body("audit"),name=A.endpoint;
 const map=JSON.parse(body("operand_map")),donors=JSON.parse(body("donor_provenance"));
 check("author-input-whole",()=>equal(ident(I.author_input.body),I.author_input.record));
 for(const [g,v] of Object.entries(P))check("direct-body:"+g,()=>g===v.record.computed_git_blob&&equal(ident(v.body),v.record));
 for(const [label,v] of Object.entries(I.late_records||{}))check("late-record:"+label,()=>equal(ident(v.body),v.record));
 for(const [label,v] of Object.entries(I.current_sources||{}))check("current-source:"+label,()=>equal(ident(v.body),v.record));
 check("preserved-source-before-repair",()=>A.roles.source==="371728ecad33c93b299d07f2d4131ff508785c43");
 check("selected-repaired-source",()=>I.current_sources.source.record.computed_git_blob==="b0712e74ac02ed216108ae5b8faa95e7fcf639d8");
 check("selected-audit",()=>A.roles.audit==="ac549f56011e0a737aa8f3f864b0758b06b60caf");
 const t=splitDeclaration(s,name),p=splitDeclaration(body("original_parent"),"global_not_nine_earlier_history");
 check("literal-original8",()=>t.header===p.header&&argumentCount(t.header)===8);
 check("whole-parent-first",()=>t.result.startsWith("("+p.result+") ∧")&&s.includes("refine ⟨hOld,?_⟩"));
 check("original8-map",()=>t.header===map.original_header.trim());
 const returnedInlets = "∀ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L →\n    columnSum g W 0=11 →\n    carry (columnSum p L) L=0 →\n    carry (T (columnSum p L) L) L=0 →\n    carry (R (columnSum p L) L) L=0 →\n    columnSum g W 1=9 → columnSum p L 1=7 →";
 check("whole-returned-type",()=>t.result==="("+map.whole_parent_result.trim()+") ∧\n    "+returnedInlets+"\n    "+map.complete_payload.trim());
 const ex=auditExamples(a);
 check("two-imported-examples",()=>ex.length===2);
 check("full8-audit-header",()=>ex[0].header===t.header&&argumentCount(ex[0].header)===8);
 check("full8-audit-result",()=>ex[0].result===t.result);
 check("full17-audit-header",()=>argumentCount(ex[1].header)===17&&ex[1].header===t.header+"\n"+map.returned_header);
 check("full17-returned-let-payload",()=>ex[1].result===map.complete_payload.trim());
 check("full8-audit-application",()=>ex[0].proof==="exact "+A.namespace+"."+name+" t ell W d e g hCommon hK3");
 check("full17-audit-application",()=>ex[1].proof==="exact ("+A.namespace+"."+name+" t ell W d e g hCommon hK3).2\n    p L hHistory hEleven hcU hcT hcR hGNine hUSeven");
 check("audit-import-and-axioms",()=>a.startsWith("import "+A.module+"\n")&&a.includes("#print axioms "+A.namespace+"."+name));
 for(const c of donors.exact_declarations){
  check("literal-donor:"+c.name,()=>privateBody(s,c.name)===c.body.trim()&&privateBody(P[c.donor.computed_git_blob].body,c.name)===c.body.trim());
 }
 for(const c of donors.adapted_declarations){
  check("adapted-selected:"+c.name,()=>c.name==="first_guarded_departure"?privateBody(s,c.name)===privateBody(body("guarded_donor_source"),c.name).replace("(hj : 3≤j)","(hj : 2≤j)"):privateBody(s,c.name)===c.after.trim());
  check("adapted-before-present:"+c.name,()=>P[c.donor.computed_git_blob].body.includes(c.before));
  let mapped=c.before;
  for(const x of c.spans)mapped=mapped.replace(x.before,x.after);
  check("adapted-exact-spans:"+c.name,()=>mapped===c.after);
 }
 check("guarded-proof-only-weakened-inlet",()=>donors.adapted_declarations.find(x=>x.name==="first_guarded_departure").spans.length===1&&donors.adapted_declarations.find(x=>x.name==="first_guarded_departure").spans[0].before==="(hj : 3≤j)"&&donors.adapted_declarations.find(x=>x.name==="first_guarded_departure").spans[0].after==="(hj : 2≤j)");
 check("new-helper-coverage",()=>I.manual.helper_assessments.length===13&&I.manual.helper_assessments.every(x=>s.includes("private theorem "+x.helper)));
 check("exact-support-inlet",()=>s.includes("scalar_support_seven")&&s.includes("rw [hUSeven,hQNine] at hSupport"));
 check("physical-current-inlets",()=>s.includes("change T u L 2=(u 2)%10+(u 2+carry u (L-3))%10 at he")&&s.includes("change R u L 2=(T u L 2+1)%10+"));
 check("same-width",()=>s.includes("have hWL : W=L := by omega")&&s.includes("have hWidthGrow : L=N+1 := by simpa [nextWidth,hAG] using hNL.symm"));
 check("same-t-minus-seven",()=>s.includes("numeric196_width_bounds (t-7)")&&s.includes("rw [show t-7+1=t-6 by omega]"));
 check("bounded-canonical-map",()=>s.includes("have hActualMap : ∀ k, k<L → nextColumns A N k=u k")&&s.includes("(hRep k (by omega)).symm.trans (hSame k (by omega))"));
 check("first-offset6",()=>s.includes("a N 1 1 6 1 ha")&&s.includes("h1 ⟨by decide,by decide⟩"));
 check("second-offset1-2-3",()=>s.includes("a N 2 6 (x-6) (backCarry a N 1) ha")&&s.includes("hPrevious hLow rfl hNext ⟨by omega,by omega⟩"));
 check("no-zero-offset-inlet",()=>s.includes("(hValues : x=7 ∨ x=8 ∨ x=9)")&&body("offset").includes("(hOffset : 1≤c ∧ c≤8)"));
 check("incoming-free-bits",()=>t.result.includes("columnSum a N 2=(u 2-6)+9*backCarry (columnSum a N) N 2")&&t.result.includes("carry (columnSum a N) 3=backCarry (columnSum a N) N 2"));
 check("g2-nine-two-rows",()=>t.result.includes("(u 2=7 ∧ T u L 2=14 ∧ R u L 2=9")&&t.result.includes("(u 2=8 ∧ T u L 2=16 ∧ R u L 2=14"));
 check("separate-current-next-carries",()=>t.result.includes("carry (T u L) (L-3)=0")&&t.result.includes("carry (T u L) (L-3)=1"));
 check("entry-width-direction",()=>body("entry_frontier").includes("incoming_width : W + 1 = L")&&s.includes("have hWidthE := hFull.previous.original.entry.incoming_width"));
 check("same-E-profile",()=>s.includes("hFull.previous.original.entry.full.profiled")&&s.includes("hp.three (by rfl)"));
 check("mirror-k-plus-one",()=>s.includes("have hIndex : ell-1-k=ell-(k+1) := by omega"));
 check("actual-high-column",()=>s.includes("hp.earlier_high 0 (by decide)")&&s.includes("change 10≤E k at hh"));
 check("immediate-guard-scope",()=>s.includes("scalar_immediate_zero")&&s.includes("scalar_immediate_one")&&s.includes("have hE2Not13 : E 2≠13"));
 check("later-j2-application",()=>s.includes("first_guarded_departure G E V W 2 hG hE hV hGG hENG hGE hEV"));
 check("later-q-strictly-after2",()=>t.result.includes("∃ q, 2<q ∧ 2*q+1≤L"));
 check("reflected-one-G18-retained",()=>t.result.includes("G q=15 ∨ G q=16 ∨ G q=18"));
 check("selected-provider-uses-replaced",()=>I.api_provider.status==="SHARED_STD_SOURCE_REPLACEMENT_NATIVE_UNRUN"&&Object.values(I.current_sources).every(x=>!x.body.includes("Nat.find")&&x.body.includes("induction b using Nat.strongRecOn")));
 const sd=I.shared_source.body,ds=sd.indexOf("  have hLeast :"),de=sd.indexOf("  have hInlets :",ds),shared=sd.slice(ds,de);
 const matched=shared.replaceAll("4 ≤","2 ≤");
 const guarded=shared.replaceAll("4 ≤","1 ≤").replaceAll("< N","< W").replace(/\bu\b/g,"G").replace(/\bj\b/g,"q").replace(/\bhj\b/g,"hq").replace(/\bhPrefix\b/g,"hBefore").replace(/\bhkj\b/g,"hkq");
 for(const [r,expect,endToken] of [["matched_donor_source",matched,"  have hThree :"],["guarded_donor_source",guarded,"  have hjq :"],["source",guarded,"  have hjq :"]]){
  check("literal-shared-least-specialization:"+r,()=>{const b=body(r),a=b.indexOf("  have hLeast :"),z=b.indexOf(endToken,a);return a>=0&&z>a&&b.slice(a,z)===expect;});
 }
 for(const d of I.repair_deltas){
  check("new-repair-forward:"+d.role,()=>{const old=P[d.before_record.computed_git_blob].body,n=Object.values(I.current_sources).find(x=>x.record.computed_git_blob===d.after_record.computed_git_blob).body;return old.slice(d.position,d.position+d.before.length)===d.before&&old.slice(0,d.position)+d.after+old.slice(d.position+d.before.length)===n;});
  check("new-repair-reverse:"+d.role,()=>{const old=P[d.before_record.computed_git_blob].body,n=Object.values(I.current_sources).find(x=>x.record.computed_git_blob===d.after_record.computed_git_blob).body;return n.slice(d.position,d.position+d.after.length)===d.after&&n.slice(0,d.position)+d.before+n.slice(d.position+d.after.length)===old;});
 }
 const inv=JSON.parse(body("creation_inverse")),bp=inv.body_pool;
 check("inverse-counts",()=>inv.counts.pairs===2&&inv.counts.stages===3&&inv.counts.positions===3&&inv.counts.complete_bodies===4);
 const btext=v=>typeof v==="string"?v:v.body;
 for(const p of inv.pairs){
  let f=btext(bp[p.before.computed_git_blob]);
  for(const st of p.stages){
   for(const z of st.spans){if(f.slice(z.at,z.at+z.before.length)!==z.before)throw Error("forward span "+p.role);f=f.slice(0,z.at)+z.after+f.slice(z.at+z.before.length);}
   check("inverse-forward:"+p.role+":"+st.after,()=>f===btext(bp[st.after]));
  }
  check("inverse-selected:"+p.role,()=>f===btext(bp[p.after.computed_git_blob]));
  for(const st of p.stages.slice().reverse()){
   for(const z of st.spans.slice().reverse()){if(f.slice(z.at,z.at+z.after.length)!==z.after)throw Error("reverse span "+p.role);f=f.slice(0,z.at)+z.before+f.slice(z.at+z.after.length);}
   check("inverse-reverse:"+p.role+":"+st.before,()=>f===btext(bp[st.before]));
  }
  check("inverse-original:"+p.role,()=>f===btext(bp[p.before.computed_git_blob]));
 }
 check("author-first-result-retained",()=>{const x=JSON.parse(I.late_records.author_first_checks.body);return x.check_count===126&&x.failed_count===11&&x.checks.filter(z=>z.pass).length===115;});
 check("author-focused-result-retained",()=>{const x=JSON.parse(I.late_records.author_focused_checks.body);return x.check_count===45&&x.failed_count===0&&x.corrected_whole_invocations===0;});
 check("author-final-qualified",()=>{const x=JSON.parse(I.late_records.author_review.body);return x.check_evidence.effective_original_observations===126&&x.check_evidence.corrected_whole_invocations===0&&x.status==="QUALIFIED_SOURCE_REVIEW126_EFFECTIVE_NATIVE_UNRUN_API_PROVIDER_OPEN";});
 const ri=JSON.parse(I.late_records.repair_inverse.body);
 check("new-repair-counts",()=>ri.counts.pairs===3&&ri.counts.stages===3&&ri.counts.positions===3&&ri.counts.complete_source_bodies===6&&ri.counts.unchanged_audit_bodies===3);
 for(const pair of ri.pairs){
  check("repair-whole-pair:"+pair.role,()=>equal(ident(pair.before.body),pair.before.record)&&equal(ident(pair.after.body),pair.after.record)&&equal(ident(pair.unchanged_audit.body),pair.unchanged_audit.record));
  check("repair-inverse-both-directions:"+pair.role,()=>{const z=pair.spans[0],a=pair.before.body,b=pair.after.body;return pair.spans.length===1&&a.slice(z.at,z.at+z.before.length)===z.before&&a.slice(0,z.at)+z.after+a.slice(z.at+z.before.length)===b&&b.slice(z.at,z.at+z.after.length)===z.after&&b.slice(0,z.at)+z.before+b.slice(z.at+z.after.length)===a;});
  check("repair-selected-pin:"+pair.role,()=>Object.values(I.current_sources).some(x=>equal(x.record,pair.after.record)&&x.body===pair.after.body));
 }
 check("repair-author51-preserved",()=>{const r=JSON.parse(I.late_records.repair_author_review.body);return r.comparison.count===51&&r.comparison.passed===51&&r.comparison.failed===0&&r.comparison.invocations===1&&r.comparison.old_gate_invocations===0;});
 const failures=out.filter(x=>!x.pass);
 return {schema:"p196-nine-seven-independent433-checks-v1",status:failures.length?"FAIL_BOUNDED_COMPARISON":"PASS_BOUNDED_SELECTED_SOURCE_COMPARISON_NATIVE_UNRUN",observations:out,counts:{total:out.length,passed:out.length-failures.length,failed:failures.length},failures,api_provider:I.api_provider,qualification:"The former Nat.find seam is replaced by the exact reviewed370 Std strong-recursion block. This literal source comparison does not establish native admission.",execution:{author_checker:0,ancestor_gate:0,native:0,finite_enumeration:0}};
}