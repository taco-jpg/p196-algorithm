function checkGenericRepairEnvelope(D,H,render,makeFixture){
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),checks=[],check=(name,b)=>{checks.push({name,pass:!!b});if(!b)throw Error(name);},m=D.manifest,t=D.templates,s=D.scope;
 for(const [name,pin,text]of [["manifest",t.prepared_manifest,D.manifest_utf8],["renderer",t.renderer,D.renderer],["controller",D.activation.controller,D.controller],["action",m.action_identity,D.action],["workflow",m.workflow_identity,D.workflow]])check(name+" exact bound bytes",same(pin,H(text)));
 check("activation exact schema",D.activation.schema==="FFBA_PADDED_ARTIFACT_ONLY_ACTIVATE_ONLY_V1");check("activation exact source",same(D.activation.source_git_blobs,[s.source]));
 check("Root-only freeze fields",same(m.activation_policy.permitted_freeze_fields,["status","review_evidence.current_distinct_control_review","review_evidence.Root_freeze_review"]));
 check("activation new path",m.activation_policy.sole_added_activation_file===s.prefix+"/ACTIVATE.json");
 check("template exact source",t.bindings[0].source.git_blob===s.source&&t.bindings[0].path===m.global_source_entry_prefix+"/"+s.source+".json");
 check("template shape",t.binding_field_count===31&&t.admission_field_count===7&&t.binding_count===1);
 check("template correct delimiters",same(t.admission_delimiters,[s.admission_begin,s.admission_end]));
 check("current manifest delimiters",same(m.root_binding_details.admission_delimiters,{begin:s.admission_begin,end:s.admission_end}));
 const d=makeFixture(m,D.catalog_utf8,D.providers_utf8,H,render),out=render(d,H),B=s.admission_begin,E=s.admission_end;
 check("literal raw JSON output",out.raw_admission===B+"\n"+JSON.stringify(out.admission,null,2)+"\n"+E);
 function parse(body){const n=x=>body.split(x).length-1;if(n(B)!==1||n(E)!==1)throw Error("unique markers");const a=body.indexOf(B)+B.length,b=body.indexOf(E);if(a>=b)throw Error("marker order");const raw=body.slice(a,b).trim();if(raw.includes("\x60\x60\x60"))throw Error("raw JSON");const o=JSON.parse(raw),keys=["schema","repository","run_id","run_attempt","head","manifest","entries"];if(!o||Array.isArray(o)||!same(Object.keys(o).sort(),keys.sort())||typeof o.run_id!=="string"||!Number.isInteger(o.run_attempt)||!Array.isArray(o.entries))throw Error("typed keys");if(!same(o,out.admission))throw Error("exact current original authority");return o;}
 const other="<!-- FFBA_ROOT_CAUSAL12_FIRST_ENTRY_ADMISSIONS_V1 -->\n{}\n<!-- /FFBA_ROOT_CAUSAL12_FIRST_ENTRY_ADMISSIONS_V1 -->";
 check("coexistence before",same(parse(other+"\n"+out.raw_admission),out.admission));check("coexistence after",same(parse(out.raw_admission+"\n"+other),out.admission));
 const wrong=JSON.parse(JSON.stringify(out.admission));wrong.frozen_manifest=wrong.manifest;delete wrong.manifest;
 const cases=[["missing marker",out.raw_admission.replace(B,"")],["duplicate marker",out.raw_admission+"\n"+B],["reversed markers",E+"\n{}\n"+B],["fenced JSON",B+"\n\x60\x60\x60\n"+JSON.stringify(out.admission)+"\n\x60\x60\x60\n"+E],["wrong manifest key",B+"\n"+JSON.stringify(wrong)+"\n"+E],["foreign run",out.raw_admission.replace('"run_id": "'+d.run.id+'"','"run_id": "1"')]];
 const negatives=cases.map(([name,body])=>{let error=null;try{parse(body);}catch(e){error=String(e.message);}check("reject "+name,error!==null);return{name,rejected:true,error};});
 return{schema:"GENERIC_REPAIR01_ENVELOPE_AND_DELIMITER_CHECKS_V1",status:"PASS",comparisons:checks.length,checks,negatives,actual_authority_created:false,native_processes:0,repository_mutations:0};
}
