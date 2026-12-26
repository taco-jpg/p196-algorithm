function checkTenFourFive(I,H){
 const checks=[],ok=(id,p,details)=>checks.push({id,pass:!!p,...(details===undefined?{}:{details})});
 const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=(r,p,label)=>{const h=H(r.content);ok(label+"-bytes",h.bytes===p.bytes);ok(label+"-sha256",h.sha256===p.sha256);ok(label+"-git",h.git_blob===(p.git_blob||p.git_blob_sha1));};
 const P=I.identity.pair,M=I.identity.module,E=I.identity.endpoint,s=I.source.content,a=I.audit.content;
 const docs=Object.fromEntries(Object.entries(I.documents).map(([k,v])=>[k,v.content]));
 const A=JSON.parse(docs["AUTHOR_INPUTS.json"]),api=JSON.parse(docs["API_BINDINGS.json"]),reuse=JSON.parse(docs["REUSE_AND_DEPENDENCY_BINDINGS.json"]);
 const decls=src=>{const m=[...src.matchAll(/^(private )?(def|theorem)\s+([A-Za-z0-9_]+)/gm)];return m.map((v,i)=>{const next=i+1<m.length?m[i+1].index:src.search(/^#print/m);const end=next<0?src.length:next;const whole=src.slice(v.index,end);const assign=whole.indexOf(":=");return{name:v[3],private:!!v[1],kind:v[2],whole,rawType:whole.slice(v[0].length,assign),header:whole.slice(0,assign),body:whole.slice(assign),start:v.index};});};
 const DS=decls(s),DM=Object.fromEntries(DS.map(d=>[d.name,d])),publics=DS.filter(d=>!d.private),simple=E.split(".").pop(),pub=DM[simple];
 const examples=[...a.matchAll(/^example\b/gm)],em=examples[0],exEnd=em?a.indexOf(":=",em.index+em[0].length):-1,rawAudit=em?a.slice(em.index+em[0].length,exEnd):"";
 const binders=raw=>{const names=[];let i=0;while(i<raw.length){while(/\s/.test(raw[i]||""))i++;if(raw[i]!=="(")break;let level=1,j=i+1;for(;j<raw.length&&level;j++){if(raw[j]==="(")level++;if(raw[j]===")")level--;}if(level)throw Error("unclosed explicit binder");const inside=raw.slice(i+1,j-1),colon=inside.indexOf(":");names.push(...inside.slice(0,colon).trim().split(/\s+/));i=j;}return names;};
 const imports=src=>[...src.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]);
 pin(I.source,I.constants.source,"paired-source");pin(I.audit,I.constants.audit,"paired-audit");
 ok("source-pair-origin",I.source.commit===P);ok("audit-pair-origin",I.audit.commit===P);
 ok("source-author-input-complete-equality",A.source.content===s);ok("audit-author-input-complete-equality",A.audit.content===a);
 ok("foundation-only-import",equal(imports(s),["P196.Foundations.LychrelDigitSums"]));
 ok("sole-audit-import",equal(imports(a),[M]));
 ok("seventeen-declarations",DS.length===17);
 ok("sixteen-private-declarations",DS.filter(x=>x.private).length===16);
 ok("one-public-endpoint",publics.length===1&&publics[0].name===simple);
 ok("one-audit-example",examples.length===1);
 ok("no-added-axioms-placeholders-or-native-decision",!/\b(?:sorry|admit|native_decide|unsafe|axiom)\b/.test(s+"\n"+a));
 for(const option of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"]){ok("source-"+option,s.includes(option));ok("audit-"+option,a.includes(option));}
 ok("namespace-open",s.includes("namespace "+M));ok("namespace-close",s.trimEnd().endsWith("end "+M));
 const prints=[...s.matchAll(/^#print axioms\s+(\S+)/gm)],aprints=[...a.matchAll(/^#print axioms\s+(\S+)/gm)];
 ok("source-print-bare-inside-namespace",prints.length===1&&prints[0][1]===simple&&prints[0].index>s.indexOf("namespace "+M)&&prints[0].index<s.lastIndexOf("end "+M));
 ok("audit-print-full-fqn",aprints.length===1&&aprints[0][1]===E);
 ok("raw-public-audit-equality",pub.rawType===rawAudit);
 ok("trimmed-public-audit-equality",pub.rawType.trim()===rawAudit.trim());
 ok("raw-type-size-2367",H(pub.rawType).bytes===2367);ok("trimmed-type-size-2361",H(pub.rawType.trim()).bytes===2361);
 const order=binders(pub.rawType);ok("thirteen-explicit-callers",order.length===13);ok("caller-order",equal(order,["k","W","a","c","d","hk","hcanon","hW","hab","hcb","h0","h1","h2"]));ok("audit-binder-order",equal(binders(rawAudit),order));
 const auditBody=a.slice(exEnd+2,a.indexOf("#print",exEnd)).replace(/\s+/g," ").trim();
 ok("literal-full-audit-application",auditBody==="by exact "+E+" "+order.join(" "));
 for(const [field,want]of [["full_public_types",pub.rawType.trim()],["full_expanded_types",rawAudit.trim()],["raw_public_types",pub.rawType],["raw_expanded_types",rawAudit]]){ok("author-api-"+field,api[field][E]===want);ok("serialized-author-api-"+field,A.api[field][E]===want);}
 ok("author-api-count",api.explicit_argument_counts[E]===13);ok("author-api-order",equal(api.argument_order[E],order));
 ok("author-api-full-equality-flag",api.full_expanded_audit_matches_public_type_byte_for_byte===true);
 ok("author-api-raw-equality-flag",api.raw_public_and_audit_byte_identical===true);
 ok("author-api-status",api.native_acceptance===false&&api.independent_source_approval===false);
 ok("api-source-origin",api.source.commit===P&&api.source.sha256===I.constants.source.sha256);
 ok("api-audit-origin",api.audit.commit===P&&api.audit.sha256===I.constants.audit.sha256);
 ok("no-extra-history-guard",!pub.rawType.slice(0,pub.rawType.indexOf(" :\n")).includes("Admissible"));
 for(const [name,fragment]of Object.entries(I.required_type_fragments))ok("public-preserves-"+name,pub.rawType.includes(fragment));
 const donorFiles=A.donor_files;ok("two-complete-donor-files",donorFiles.length===2);
 for(let j=0;j<donorFiles.length;j++){const r=donorFiles[j],c=I.constants.donors[j];pin(r,c,"donor-file-"+j);ok("donor-origin-"+j,r.commit===c.commit&&r.path===c.path);}
 ok("twelve-donor-maps",A.donors.length===12&&reuse.private_declarations.length===12);
 const donorNames=[];
 for(const d of A.donors){
  const name=d.name,origin=d.origin,file=donorFiles.find(f=>f.commit===origin.commit&&f.path===origin.path),dd=file&&decls(file.content).find(x=>x.name===name),authorReuse=reuse.private_declarations.find(x=>x.name===name);
  donorNames.push(name);
  ok("current-whole-donor-"+name,!!DM[name]&&DM[name].whole===d.whole);
  ok("original-whole-donor-"+name,!!dd&&dd.whole===d.whole);
  ok("donor-body-pin-"+name,equal(H(d.whole),d.pin));
  ok("donor-map-copy-"+name,!!authorReuse&&equal(authorReuse,d));
 }
 ok("donor-order",equal(donorNames,I.constants.donor_names));
 ok("ten-tennine-two-fivenine",A.donors.filter(d=>d.origin.commit===I.constants.donors[0].commit).length===10&&A.donors.filter(d=>d.origin.commit===I.constants.donors[1].commit).length===2);
 ok("four-new-private-names",equal(DS.filter(d=>d.private&&!donorNames.includes(d.name)).map(d=>d.name),["growing_four_after_nine","growing_five_after_fourteen","nongrowing_ten_four_five","growing_ten_four_five"]));
 const assembly=A.assembly,reconstructed=assembly.preamble+assembly.donor_names.map(n=>A.donors.find(d=>d.name===n).whole).join("")+assembly.new_scalars+assembly.profile_parts.join("")+assembly.public_parts.join("")+assembly.footer;
 ok("complete-source-assembly",reconstructed===s);
 ok("published-source-assembly-document",equal(JSON.parse(docs["SOURCE_ASSEMBLY.json"]),assembly));
 ok("published-reuse-origin-count",reuse.private_donor_count===12);
 ok("new-scalars-explicit-or-construction",DM.growing_five_after_fourteen.body.includes("exact Or.inl")&&DM.growing_five_after_fourteen.body.includes("exact Or.inr (Or.inl")&&DM.growing_five_after_fourteen.body.includes("exact Or.inr (Or.inr"));
 ok("new-scalars-normalize-hypotheses-only",DM.growing_five_after_fourteen.body.includes("] at _hback _hout\n")&&!DM.growing_five_after_fourteen.body.includes("⊢"));
 ok("new-scalars-retain-x9",DM.growing_five_after_fourteen.rawType.includes("x = 9 ∧ u = 1 ∧ v = 1"));
 ok("new-scalars-retain-x0",DM.growing_five_after_fourteen.rawType.includes("x = 0 ∧ u = 0"));
 ok("new-scalars-retain-x18",DM.growing_five_after_fourteen.rawType.includes("x = 18 ∧ u = 1"));
 const g=DM.growing_ten_four_five.body,n=DM.nongrowing_ten_four_five.body,b=pub.body;
 for(const [id,fragment]of Object.entries(I.required_proof_fragments))ok("proof-site-"+id,s.includes(fragment));
 ok("nongrowing-uses-two-accepted-affine-scalars",n.includes("ng_fourteen_four_second")&&n.includes("ng_fourteen_five_third"));
 ok("growing-uses-same-carry-high-transition",g.includes("high_transition p L 1")&&g.includes("high_transition p L 2"));
 ok("growing-computes-actual-low-carries",g.includes("have hl2 : carry p 2 = 1")&&g.split("have hl3 : carry p 3 =").length===4);
 ok("public-single-predecessor-application",(b.match(/\bactual_predecessor\b/g)||[]).length===1);
 ok("public-no-width-substitution",!/\bsubst\b/.test(b));
 ok("public-typed-middle-carry",b.includes("have hh3n : carry (columnSum r L) 3 = 1-c")&&b.includes("hl3.symm.trans hh3n"));
 ok("public-preserves-all-four-constructor-arms",(b.match(/simp only \[hp0,hp1,hp2\]/g)||[]).length===4);
 const cr=JSON.parse(docs["PREPAIR_ASSEMBLY_CORRECTION.json"]);pin({content:cr.before_source},cr.before_pin,"prepair-before");pin({content:cr.after_source},cr.after_pin,"prepair-after");ok("prepair-current-source-exact",cr.after_source===s);
 let f=cr.before_source,iv=cr.after_source;for(const z of cr.frames){ok("prepair-forward-unique-"+z.name,f.split(z.before).length===2);f=f.replace(z.before,z.after);}
 for(const z of cr.frames.slice().reverse()){if(z.after===""){const anchor="#print axioms "+simple;ok("prepair-removed-check-anchor",iv.split(anchor).length===2);iv=iv.replace(anchor,z.before+anchor);}else{ok("prepair-inverse-unique-"+z.name,iv.split(z.after).length===2);iv=iv.replace(z.after,z.before);}}
 ok("prepair-full-forward",f===s);ok("prepair-full-inverse",iv===cr.before_source);
 ok("prepair-failed-twelve-donor-layout-checks-preserved",cr.original_donor_block_checks_failed===12&&cr.original_donor_block_checks_passed===0&&cr.current_donor_block_checks_passed===12);
 ok("prepair-no-scalar-rerun",cr.scalar_diagnostic_reexecuted===false);
 const author=JSON.parse(docs["AUTHOR_CHECKS.json"]);ok("author101-attributed-record",author.checks_passed===101&&author.checks_failed===0&&author.checks.length===101&&author.checks.every(x=>x.pass));
 const diag=JSON.parse(docs["NEW_SCALAR_DIAGNOSTICS.json"]);ok("saved-scalar-only228-seven-zero",A.scalar_diagnostic.result.assignments===228&&A.scalar_diagnostic.result.antecedents===7&&A.scalar_diagnostic.result.failed===0);
 ok("saved-scalar-program-text-exact",docs["check_new_scalars.js"]===A.scalar_diagnostic.program);
 ok("saved-scalar-program-pin",equal(H(A.scalar_diagnostic.program),A.scalar_diagnostic.program_pin));
 ok("saved-scalar-single-author-execution",A.scalar_diagnostic.execution_count===1);
 ok("no-reviewer-scalar-execution",I.actions.scalar_census_invocations===0);
 for(let j=0;j<A.accepted_receipts.length;j++){
  const r=A.accepted_receipts[j],c=I.constants.receipts[j];pin(r,c,"accepted-receipt-"+j);ok("receipt-origin-"+j,r.commit===c.commit&&r.path===c.path);
  const v=JSON.parse(r.content);ok("receipt-success-"+j,v.status==="TRANSCRIPT_VALID_FULL_NATIVE_RESULT"&&v.checks_failed===0&&v.checks_passed===c.checks);
  ok("receipt-actual-job-"+j,v.identity.run_id===c.run&&v.identity.job_id===c.job&&v.identity.run_attempt===1);
  const ar=v.accepted.find(x=>x.module===c.module);ok("receipt-donor-accepted-"+j,!!ar&&v.partition.accepted.includes(c.module));
  if(ar){ok("receipt-donor-source-sha-"+j,ar.source_sha256===I.constants.donors[j].sha256);ok("receipt-donor-source-size-"+j,ar.source_bytes===I.constants.donors[j].bytes);
   ok("receipt-donor-three-stages-"+j,ar.stage_receipts.length===3&&ar.stage_receipts.every(x=>x.status==="PASS")&&equal(ar.stage_receipts.map(x=>x.name.split("-").slice(1).join("-")),["compile","replay","audit"]));
   ok("receipt-donor-object-"+j,ar.object.bytes===c.object.bytes&&ar.object.sha256===c.object.sha256);
   ok("receipt-standard-axioms-"+j,Object.values(ar.observed_axioms).every(x=>equal(x.slice().sort(),["Classical.choice","Quot.sound","propext"].sort())));
   ok("donor-doc-accepted-record-"+j,equal(ar,reuse.accepted_donor_records[j]));
  }
 }
 const docNames=Object.keys(I.documents).filter(x=>x!=="PUBLICATION_READBACK.json").sort(),changes=I.documentary_delta;
 ok("twentytwo-documentary-additions",changes.length===22&&changes.every(x=>x.status==="added")&&equal(changes.map(x=>x.path.split(I.identity.prefix+"/")[1]).sort(),docNames));
 for(const[name,r]of Object.entries(I.documents)){const p=H(r.content);ok("complete-document-hash-"+name,p.git_blob===r.pin.git_blob&&p.sha256===r.pin.sha256&&p.bytes===r.pin.bytes);const cm=name==="PUBLICATION_READBACK.json"?I.final_delta[0]:changes.find(x=>x.path===r.path);ok("actual-document-git-metadata-"+name,!!cm&&cm.git_blob===p.git_blob);}
 ok("receipt-only-final",I.final_delta.length===1&&I.final_delta[0].status==="added"&&I.final_delta[0].path===I.identity.prefix+"/PUBLICATION_READBACK.json");
 ok("all-source-native-pending",api.native_acceptance===false&&reuse.native_acceptance===false);
 ok("all-prohibited-actions-zero",Object.values(I.actions).every(v=>v===0));
 return {schema:"p196-r126-ten-four-five-independent-static-checks-v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",checks_passed:checks.filter(c=>c.pass).length,checks_failed:checks.filter(c=>!c.pass).length,checks,failures:checks.filter(c=>!c.pass),declarations:DS.map(d=>({name:d.name,private:d.private,kind:d.kind,pin:H(d.whole)})),api:{module:M,endpoint:E,raw_public_type:pub.rawType,raw_expanded_type:rawAudit,full_public_type:pub.rawType.trim(),full_expanded_type:rawAudit.trim(),raw_type_pin:H(pub.rawType),trimmed_type_pin:H(pub.rawType.trim()),argument_order:order,explicit_arguments:order.length,source_imports:imports(s),audit_imports:imports(a),source_axiom_commands:prints.map(p=>p[1]),resolved_source_axiom_commands:[E],audit_axiom_commands:aprints.map(p=>p[1])},donor_names:donorNames,scalar_census_invocations:0,native_invocations:0,original_endpoint_actions:0,binary_reads:0,ref_mutations:0};
}
