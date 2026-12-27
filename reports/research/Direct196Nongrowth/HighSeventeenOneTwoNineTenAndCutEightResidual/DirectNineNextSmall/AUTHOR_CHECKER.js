function check(I){
 const B=JSON.parse(I.build_input_raw),H=new Function(B.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(B.parser+";return{decl,prop,spine,compact};")();
 const pin=s=>{const b=H.utf8(s);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)}},eq=(a,b)=>P.compact(a)===P.compact(b),C=[];
 function add(id,pass,evidence){C.push({id,pass:!!pass,evidence});if(!pass)throw Error(id);}
 for(const[k,v]of Object.entries({parent_source:B.parent.source,parent_audit:B.parent.audit,parent_metadata:B.parent.metadata,Foundation:B.foundation,...I.outputs})){
  const q=pin(v.raw);for(const p of["git_blob","bytes","sha256"])add(k+"-"+p,q[p]===v.pin[p],q[p]);
 }
 for(const[k,v]of Object.entries(I.output_custody))add("custody-"+k,v.genuine_create&&v.full_readback,v);
 add("saved-code",pin(I.builder.raw).git_blob===I.builder.pin.git_blob,I.builder.pin);
 add("saved-input",pin(I.build_input_raw).git_blob===I.build_input_pin.git_blob,I.build_input_pin);
 add("two-builds",I.build_receipt.saved_before_execution&&I.build_receipt.runs===2&&I.build_receipt.whole_equal,I.build_receipt);
 const s=I.outputs.source.raw,a=I.outputs.audit.raw,delta=JSON.parse(I.outputs.delta.raw),meta=JSON.parse(I.outputs.metadata.raw);
 const d=P.decl(s,"theorem "+B.endpoint),old=P.decl(B.parent.source.raw,"theorem three_growing_four_eighteen_next_nine");
 add("full20",d.names.length===20&&JSON.stringify(d.names)===JSON.stringify(old.names),d.names);
 add("single-domain-change",d.domain.replace("(hFNext : f (i+1)≤3)","(hFNext : f (i+1)=18)")===old.domain,d.domain);
 add("literal-proof",d.body===B.proof,"Complete saved ordinary proof.");
 add("literal-result",d.result===B.result,d.result);
 add("whole-parent-inverse",s.replace(delta.new_declaration,"")===B.parent.source.raw,"All old20/18/20 declarations and helpers remain exact.");
 add("whole-old-audit",a.startsWith(B.parent.audit.raw),"Literal imported-audit prefix.");
 const ad=P.decl(a,"example",B.parent.audit.raw.length),at=P.prop(ad.result);
 add("full-new-audit",ad.domain===""&&at.kind==="forall"&&eq(at.binders,d.domain)&&eq(at.body.raw,d.result),ad.header);
 add("audit-application",ad.body==="by\n  exact "+B.module+"."+B.endpoint,ad.body);
 add("metadata",meta.new_endpoint.arity===20&&meta.new_endpoint.complete_type==="∀ "+d.domain+", "+d.result,meta.new_endpoint);
 const r=P.spine(P.prop(d.result)),want=["a (i+1)=f (i+1)+4","e (i+1)=f (i+1)+11","d (i+1)=f (i+1)+9","9≤d (i+1)","d (i+1)≤12","backCarry f L (i+1)=0","backCarry a (L+1) (i+1)=0","backCarry e (L+2) (i+1)=1","carry f (i+2)=0","carry a (i+2)=0","carry e (i+2)=1"];
 add("eleven-fields",r.length===11,r.map(x=>x.raw));want.forEach((x,n)=>add("field-"+n,eq(r[n].raw,x),x));
 add("literal-normalized-prelude",B.prelude===old.body.slice(0,old.body.indexOf("  have hLowNextF"))&&d.body.startsWith(B.prelude),"Three normalized growing balances and complete actual column inequalities reused literally.");
 for(const name of["carry_bounded","next_column_overflow_interior","column_equation","output_bounded","back_column_equation"])add("Foundation-"+name,B.foundation.raw.includes("theorem "+name),name);
 const stages=["hLowNextF : carry f (i+2)=0","hBackNextF : backCarry f L (i+1)=0","hAExact : a (i+1)=f (i+1)+4","hARange : 4≤a (i+1) ∧ a (i+1)≤7","hLowNextA : carry a (i+2)=0","hBackNextA : backCarry a (L+1) (i+1)=0","hEExact : e (i+1)=f (i+1)+11","hERange : 11≤e (i+1) ∧ e (i+1)≤14","hLowNextE : carry e (i+2)=1","hBackNextE : backCarry e (L+2) (i+1)=1","hDExact : d (i+1)=f (i+1)+9"];
 stages.forEach(x=>add("analytic-"+x,d.body.includes("have "+x+" := by omega"),x));
 const rows=[];
 for(let x=0;x<=3;x++)for(let fb=0;fb<=1;fb++)for(let ab=0;ab<=1;ab++)for(let eb=0;eb<=1;eb++){
  const bf=Math.floor((x+fb)/10),lf=Math.floor(x/10),av=x+4+bf-10*lf;
  const ba=Math.floor((av+ab)/10),la=Math.floor(av/10),ev=av+7+ba-10*la;
  const be=Math.floor((ev+eb)/10),le=Math.floor((ev+1)/10),dv=ev+17+be-10*(le+1);
  const row={f:x,free_after:[fb,ab,eb],a:av,e:ev,d:dv,back:[bf,ba,be],low_after:[lf,la,le]};
  add("corner-"+rows.length,av===x+4&&ev===x+11&&dv===x+9&&dv>=9&&dv<=12&&bf===0&&ba===0&&be===1&&lf===0&&la===0&&le===1,row);rows.push(row);
 }
 add("all-free-after-corners",rows.length===32,"Four coefficients times eight free reflected-after triples; no full-word/model search.");
 add("material-inlet-ports",d.domain.includes("f i=4")&&d.domain.includes("a i=7 ∧ e i=16")&&d.domain.includes("backCarry e (L+2) i=1")&&d.domain.includes("carry e (i+1)=1"),"All actual prior/current carry assumptions remain explicit.");
 add("exact-room",d.domain.includes("hRoom : i+1<L"),"Interior column, arbitrary width.");
 add("Foundation-only",JSON.stringify(s.match(/^import .*$/gm))===JSON.stringify(["import P196.Foundations.LychrelDigitSums"]),"Exact old import.");
 add("ordinary-proof",!/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(d.body),"Foundation inequalities and omega.");
 add("no-supplier-replay",I.executed_parent_builder===false&&I.executed_parent_checker===false,"Prior supplier suites not executed.");
 add("source-only",B.native===0&&I.native===0,"No Lean execution.");
 const findings=["Whole old20/18/20 source and audits remain literal.","New full20 changes only the next-coefficient premise.","Fnext≤3 forces actual reflected-next0 and low-after0.","A=Fnext+4≤7 forces the analogous A ports0.","E=Fnext+11 lies in11..14 and has both actual ports1.","D=Fnext+9 gives the complete lower9/upper12 conclusion.","All three reflected-after bits remain free.","The32 scalar corners supplement, rather than replace, the universal Lean proof.","No actual196 occurrence, finite-word realization or independent/native claim."];
 return{schema:"p196-four-small-next-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",independent:false,checks:C.length,findings:findings.length,check_results:C,finding_results:findings,scalar_rows:rows,outputs:Object.fromEntries(Object.entries(I.outputs).map(([k,v])=>[k,v.pin])),native:0};
}