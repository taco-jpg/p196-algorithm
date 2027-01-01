function reviewMinimal24(I,H){
 const {source:S,api:A,parentAPI:P,receipt,adoption:adopt,defs,foundation,audit}=I,checks=[];
 const ck=(name,v)=>{checks.push({name,passed:!!v});if(!v)throw Error(name);};
 const eqid=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 ck("source API exact",A.source.full_text===S&&eqid(H.id(S),A.source.identity));
 ck("audit API exact",A.audit.full_text===audit&&eqid(H.id(audit),A.audit.identity));
 for(let i=0;i<A.complete_source_captures.length;i++){const c=A.complete_source_captures[i];ck("source capture "+i,S.slice(c.start,c.start+c.full_text.length)===c.full_text&&eqid(H.id(c.full_text),c.identity));}
 ck("sole import",(S.match(/^import .+$/gm)||[]).join("")==="import P196.OriginalCountObserver.CarryParityFactor");
 ck("parent source identity",eqid(H.id(A.accepted_direct_parent.full_text),A.accepted_direct_parent.identity));
 ck("parent receipt source",eqid(receipt.source,A.accepted_direct_parent.identity)&&receipt.exact_source_utf8===A.accepted_direct_parent.full_text);
 ck("parent full PASS",receipt.status==="PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS"&&receipt.invocations===1);
 ck("parent object",receipt.object.git_blob===A.accepted_direct_parent.object);
 for(const n of ["compile","official_checker","imported_axiom_audit"])ck("parent stage "+n,receipt.stages[n].process_created===true&&receipt.stages[n].exit_code===0&&!receipt.stages[n].wall_timeout);
 for(const n of ["inline_axiom_audit","imported_axiom_audit"])ck("parent audit "+n,receipt[n].passed&&receipt[n].reports.length===3&&receipt[n].reports.every(r=>r.axioms.every(a=>["propext","Classical.choice","Quot.sound"].includes(a))));
 ck("parent original adoption run",adopt.run_id===A.accepted_direct_parent.original_run&&adopt.job_id===A.accepted_direct_parent.original_job);
 ck("parent original adoption tuple",adopt.results.some(x=>eqid(x.source,receipt.source)&&eqid(x.object,receipt.object)&&x.receipt.git_blob===A.accepted_direct_parent.original_receipt&&x.status===receipt.status));
 ck("unrelated semantics not imported",!S.includes("import P196.OriginalCountObserver.CarryParitySemantics"));
 for(const c of P.review_inputs.own_contracts.filter(c=>c.module==="P196.OriginalCountObserver.CarryParityFactor"))ck("parent declaration "+c.name,A.accepted_direct_parent.full_text.includes(c.full_declaration)&&eqid(H.id(c.full_declaration),c.identity));
 for(const c of P.review_inputs.project_contracts.filter(c=>["nextWidth","nextColumns","Admissible","Word","foldPrefix","inputCenter","carry"].includes(c.name))){
  const owner=c.owner.git_blob===H.id(defs).git_blob?defs:foundation;
  ck("called complete contract "+c.name,owner.slice(c.start_utf16,c.end_utf16).trimEnd()===c.full_declaration&&eqid(H.id(c.full_declaration),c.identity));
 }
 const words={};for(const m of S.matchAll(/^def (\w+) : Word := ⟨\[([0-9, ]*)\], (none|some \d+)⟩/gm))words[m[1]]={pairs:m[2]?m[2].split(",").map(Number):[],center:m[3]==="none"?null:Number(m[3].slice(5))};
 ck("eight exact words",Object.keys(words).length===8);
 const full=w=>w.pairs.concat(w.center===null?[]:[w.center],[...w.pairs].reverse());
 const admiss=w=>{const q=full(w);return q.length>0&&q[0]>0&&q.every((x,i)=>Number.isInteger(x)&&x>=0&&x<=18&&x===q[q.length-1-i]&&(i!==q.length-1-i||x%2===0));};
 const trans=[[0,1,2],[0,0,3],[0,4,2],[5,6,3],[5,2,2],[5,7,3],[0,3,3],[5,5,2]];
 function sig(w){let nn=0,c=0;for(const x of w.pairs){if(nn===0)nn=x===9?0:x<9?1:2;c=trans[c][x<9?0:x===9?1:2];}return [w.pairs.length,nn,c,w.center];}
 function next(w){const q=full(w),ds=[],cs=[0];let c=0;for(const x of q){ds.push((x+c)%10);c=Math.floor((x+c)/10);cs.push(c);}if(c)ds.push(c);const n=ds.length,p=[];for(let i=0;i<Math.floor(n/2);i++)p.push(ds[i]+ds[n-1-i]);return {out:{pairs:p,center:n%2?2*ds[Math.floor(n/2)]:null},q,ds,cs};}
 const rows=[];for(let i=1;i<=3;i++){const u=words["alias"+i],v=words["output"+i],x=next(u);ck("admissible physical row "+i,admiss(u));ck("complete physical map "+i,JSON.stringify(x.out)===JSON.stringify(v));ck("exact count physical row "+i,u.pairs.length===1&&v.pairs.length===1);rows.push({index:i,input:u,output:v,columns:x.q,digits:x.ds,carries:x.cs,input_signature:sig(u),output_signature:sig(v)});}
 const switches=[["seed","alias1"],["output1","alias2"],["output2","alias3"],["output3","terminal"]].map(([l,r],i)=>{ck("signature equality "+i,JSON.stringify(sig(words[l]))===JSON.stringify(sig(words[r])));ck("pair count equality "+i,words[l].pairs.length===1&&words[r].pairs.length===1);ck("center equality "+i,words[l].center===words[r].center);return {left:l,right:r,signature:sig(words[l])};});
 ck("seed original196",JSON.stringify(full(words.seed))===JSON.stringify([6+1,9+9,1+6]));
 ck("terminal admissible",admiss(words.terminal));ck("terminal Bad first disjunct",full(words.terminal).every(x=>x<=9));
 const tmpl=A.accepted_original_physical_proof_template.full_text;
 function span(t,m){const a=t.indexOf(m),b=t.indexOf("\n\n",a);if(a<0||b<0)throw Error(m);return t.slice(a,b);}
 ck("accepted finite-admissibility template",span(S,"private def FiniteAdmissible").replace(/\s+/g,"")===span(tmpl,"private def FiniteAdmissible").replace(/\s+/g,""));
 ck("accepted finite-admissibility proof",span(S,"private theorem finite_admissible")===span(tmpl,"private theorem finite_admissible"));
 const an=A.audit.ordered_names,sourceAudits=[...S.matchAll(/^#print axioms (\S+)/gm)].map(m=>"Agent107.FoldedTransducer.MinimalCarryCountObstruction."+m[1]);
 ck("five exact ordered audits",an.length===5&&JSON.stringify(an)===JSON.stringify(sourceAudits));
 ck("five public endpoints",S.match(/^theorem /gm).length===5);ck("eight theorem bodies",S.match(/^(?:private )?theorem /gm).length===8);ck("one finite decidability instance",S.match(/^private instance /gm).length===1);
 ck("no proof gaps",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(S));
 ck("closure uses every admissible source",S.includes("(hClosed : ∀ (L : Nat) (q : Nat → Nat), Admissible L q →\n      P (foldPrefix L q) →\n      P (foldPrefix (nextWidth q L) (nextColumns q L)))"));
 ck("safety is original BadWord",S.includes("BadWord L q → ¬ P (foldPrefix L q)"));
 ck("factoring retains full signature",S.includes("signature v = signature w → (P v ↔ P w)"));
 ck("signature exact coordinates",S.includes("(w.pairs.length, w.pairs.foldl firstNonNineNext 0,\n    CarryParityFactor.prefixState w, w.center)"));
 return {schema:"B537_MINIMAL24_SOURCE_PEER_CHECKS_V1",status:"STATIC_AND_FIXED_PHYSICAL_CHECKS_PASS",source:H.id(S),comparison_count:checks.length,checks,rows,switches,qualification:"Only three fixed original physical rows and four exact signatures were recomputed. No graph enumeration, compiler, binary, archive, source-entry claim, or original endpoint read."};
}
