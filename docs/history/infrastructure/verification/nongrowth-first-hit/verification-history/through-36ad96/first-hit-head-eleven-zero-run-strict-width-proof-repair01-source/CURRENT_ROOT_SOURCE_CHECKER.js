function reviewStrictWidthRepair(x,H){
const fp=H.fingerprint,eq=(a,b)=>H.canon(a)===H.canon(b),checks=[],C=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);},d=JSON.parse(x.delta),j=JSON.parse(x.join),prior=JSON.parse(x.prior_peer),types=JSON.parse(x.types);
for(const[k,sha]of Object.entries({original:"731e41baf478b3cc2fc1273477a0c91a4d7ba6c5",current:"bdc275881b60e62e8fadf98d58c8d265f7da7498",audit:"4d38e0b032a2b8ec2fceb1bc958fabc8fcb38e09",log:"f2ce6caa0e02de03d1440e4441f40841fef51f98",failure:"569a552d2741136ac2cc2460b06987d172320964",prior_peer:"645f827bb4f4dd8712cd5ebf39ca36ceed2229cb",types:"ef5245ed6f6261cc8dcda4b046fdd1739aae1c8e"}))C("Whole exact "+k,fp(x[k]).git_blob_sha1===sha);
C("One exact repair span",d.changes.length===1&&eq(d.baseline,fp(x.original))&&eq(d.current,fp(x.current))&&eq(d.unchanged_full_audit,fp(x.audit)));
const r=d.changes[0];C("One unique forward span",x.original.split(r.before).length===2);C("One unique inverse span",x.current.split(r.after).length===2);C("Exact whole forward equality",x.original.replace(r.before,r.after)===x.current);C("Exact whole inverse equality",x.current.replace(r.after,r.before)===x.original);
const declarations=s=>{const ms=[...s.matchAll(/^(?:private )?(?:theorem|def) ([A-Za-z0-9_]+)/gm)];return ms.map((m,i)=>{const text=s.slice(m.index,i+1<ms.length?ms[i+1].index:s.indexOf("\n#check",m.index));return{name:m[1],text,header:text.slice(0,text.indexOf(":="))};});},os=declarations(x.original),ns=declarations(x.current);
C("All13 declaration names/order retained",os.length===13&&eq(os.map(v=>v.name),ns.map(v=>v.name)));
for(let i=0;i<os.length;i++){C(os[i].name+" complete unchanged header",os[i].header===ns[i].header);if(os[i].name!=="flat_even_prefix_carries")C(os[i].name+" complete unchanged declaration",os[i].text===ns[i].text);}
C("Only named private proof changed",eq(os.filter((v,i)=>v.text!==ns[i].text).map(v=>v.name),["flat_even_prefix_carries"]));
C("Three mathematical definitions exact",ns.filter(v=>v.header.startsWith("def ")).length===3);
C("Compact join exact current source and unchanged full audit",eq(j.current_source,fp(x.current))&&eq(j.unchanged_full_audit,fp(x.audit)));
C("Compact join exact retained complete type map",eq(j.complete_type_inputs,fp(x.types)));
C("All four9/10/7/0 original public interfaces retained",eq(j.interfaces.map(v=>v.arity),[9,10,7,0])&&j.interfaces.every(v=>ns.find(n=>n.name===v.name)?.header===v.header));
C("Only three definition-custody rebindings",j.definition_origin_rebindings.length===3&&j.definition_origin_rebindings.every(v=>eq(v.old_source,fp(x.original))&&eq(v.current_source,fp(x.current))&&v.definition_bytes==="unchanged"));
C("Original whole type reader retained",eq(j.reader,fp(types.reader.text)));
C("Original whole type renderer retained",eq(j.renderer,fp(types.renderer.text)));
const qs=s=>s.split("\n").filter(l=>/^#(?:check|print axioms) /.test(l));
C("Eight complete source outputs unchanged",qs(x.current).length===8&&eq(qs(x.current),qs(x.original)));
C("Eight complete literal outputs unchanged",qs(x.audit).length===8);
C("Exact original Late import",eq(x.current.match(/^import .+$/gm),["import OneEightLow111FirstHitHeadElevenZeroRunLateCore"]));
C("Original strict options unchanged",eq(x.current.match(/^set_option .+$/gm),x.original.match(/^set_option .+$/gm)));
C("No placeholders or trust bypass",!/\b(?:sorry|admit|native_decide|unsafe|axiom)\b/.test(x.current));
C("Original diagnosis corrected against exact source",r.before.includes("Nat.add_zero")&&x.original.split("\n")[64].trim()==="rw [prior.1,Nat.add_zero,quotient] at row");
C("One actual rejected error at line65",[...x.log.matchAll(/\.lean:(\d+):\d+: error:/g)].map(v=>Number(v[1])).join(",")==="65"&&x.log.includes("row : carry q (i + 1) = (q i + 0) / 10")&&x.log.includes("sorryAx"));
C("Explicit definitionally equal quotient row",r.after.includes("rw [prior.1] at row")&&r.after.includes("change carry q (i+1)=q i/10 at row"));
C("Exact equality composition closes original target",r.after.endsWith("exact row.trans quotient"));
C("Original291/18 source review retained",prior.current_comparisons===291&&prior.current_assessments===18);
return{schema:"p196-root-strict-width-repair-current-checks-v1",status:"PASS_EXACT_PRIVATE_PROOF_REPAIR_NATIVE_PENDING",reviewer:"/root",current_comparisons:checks.length,checks,prior_source_suite_repeated:false,author_suite_repeated:false,native_execution:0,provider_execution:0};
}