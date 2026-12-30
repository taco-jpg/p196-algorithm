function verifyTrap4Templates(x,H){
 const checks=[],norm=v=>v===null||typeof v!=="object"?v:Array.isArray(v)?v.map(norm):Object.fromEntries(Object.keys(v).sort().map(k=>[k,norm(v[k])])),eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b)),c=(name,pass)=>checks.push({name,pass:!!pass}),clone=v=>JSON.parse(JSON.stringify(v));
 const a=x.baseline_inputs.value,b=x.inputs.value,iv=x.inputs_inverse.value,wiv=x.workflow_inverse.value,piv=x.parser_inverse.value;
 c("whole INPUTS baseline pin",eq(H.pin(x.baseline_inputs.raw),iv.baseline));c("whole INPUTS current pin",eq(H.pin(x.inputs.raw),iv.current));
 let forward=clone(a);
 for(const o of iv.operations){c("INPUTS old field "+o.field,Object.hasOwn(forward,o.field)===o.before_present&&(!o.before_present||eq(forward[o.field],o.before)));if(o.after_present)forward[o.field]=clone(o.after);else delete forward[o.field];c("INPUTS new field "+o.field,Object.hasOwn(forward,o.field)===o.after_present&&(!o.after_present||eq(forward[o.field],o.after)));}
 forward=Object.fromEntries(iv.after_key_order.map(k=>[k,forward[k]]));c("whole INPUTS exact forward",JSON.stringify(forward,null,2)+"\n"===x.inputs.raw);
 let backward=clone(b);for(const o of [...iv.operations].reverse()){if(o.before_present)backward[o.field]=clone(o.before);else delete backward[o.field];}backward=Object.fromEntries(iv.before_key_order.map(k=>[k,backward[k]]));c("whole INPUTS exact inverse",JSON.stringify(backward,null,2)+"\n"===x.baseline_inputs.raw);
 c("unique ready=false only",b.ready===false&&(x.inputs.raw.match(/"ready": false/g)||[]).length===1);
 c("source stage remains inert",b.source_stage_commit==="0".repeat(40)&&b.source_stage_tree==="0".repeat(40));
 c("exact 4/1/5/9 scope",b.scope.subjects===4&&b.scope.original_dependencies===1&&b.scope.total_modules===5&&b.scope.new_source_axiom_commands===9&&eq(b.scope,x.restoration.value.scope));
 c("fixed35",b.required_synthetic_tests===35);
 c("routes match contract",b.branch===x.contract.value.branch&&b.workflow===x.contract.value.workflow);
 c("controller pin",eq(b.controller,x.controller.pin));c("fixture pin",eq(b.tests,x.fixture.pin));c("restoration pin",eq(b.restoration,x.restoration.pin));
 c("complete old limits unchanged",eq(b.limits,a.limits));c("official toolchain unchanged",eq(b.toolchain,a.toolchain));c("official basis unchanged",eq(b.official_success_authentication_basis,a.official_success_authentication_basis));
 c("independent core and fixture gates remain pending",b.controller_review===null&&b.restoration_review===null&&b.fixture_review===null&&b.template_review===null);
 c("historical official selection remains empty",eq(b.selected_official_modules,[]));
 c("actual caps attachment excluded",!x.inputs.raw.includes("2e29ebf5521bc2c263ef055b5487343152a131ae"));
 let w=x.baseline_workflow.raw;for(const o of wiv.operations){c("workflow exact count "+o.label,w.split(o.before).length-1===o.occurrences);w=w.split(o.before).join(o.after);}c("workflow exact forward",w===x.workflow.raw);
 for(const o of [...wiv.operations].reverse())w=w.split(o.after).join(o.before);c("workflow whole inverse",w===x.baseline_workflow.raw);
 c("workflow INPUTS digest",x.workflow.raw.includes("P196_INPUTS_SHA256: "+x.inputs.pin.sha256));
 c("workflow exact routes",x.workflow.raw.includes(b.branch)&&x.workflow.raw.includes(b.workflow));
 c("workflow only one branch trigger",(x.workflow.raw.match(/^      - ci\//gm)||[]).length===1);
 c("workflow permissions unchanged",x.workflow.raw.includes("permissions:\n  contents: read\n"));
 c("workflow fixed AST35 then bounded controller",x.workflow.raw.indexOf("ast.parse(")<x.workflow.raw.indexOf("timeout --signal=TERM --kill-after=5s 120s")&&x.workflow.raw.indexOf("timeout --signal=TERM --kill-after=5s 120s")<x.workflow.raw.indexOf("timeout --signal=TERM --kill-after=15s 185m"));
 c("workflow fixture address bound unchanged",x.workflow.raw.includes("resource.RLIMIT_AS, (2147483648, 2147483648)"));
 c("workflow hard job bound unchanged",x.workflow.raw.includes("timeout-minutes: 200"));
 c("workflow artifact retention unchanged",x.workflow.raw.includes("retention-days: 90")&&x.workflow.raw.includes("overwrite: false"));
 c("parser sole insertion byte exact",x.baseline_parser.raw.slice(0,piv.offset)+piv.inserted+x.baseline_parser.raw.slice(piv.offset)===x.parser.raw);
 c("parser inverse byte exact",x.parser.raw.slice(0,piv.offset)+x.parser.raw.slice(piv.offset+piv.inserted.length)===x.baseline_parser.raw);
 c("parser inserted bytes119",H.utf8(piv.inserted).length===119&&piv.inserted_bytes===119);
 c("parser exact family prefix schema",piv.inserted==='    incoming_trap_four: {prefix: "P196_INCOMING_TRAP_FOUR", schema: "p196-incoming-trap-four-retained-text-parts-v1"},\n');
 c("parser original26 protocols exact",piv.previous_protocols===26&&piv.current_protocols===27&&piv.old_complete_function_bodies_unchanged===9);
 const failures=checks.filter(z=>!z.pass);
 return {schema:"p196-incoming-trap-four-template-source-comparison-v1",status:failures.length?"REVIEW_REQUIRED":"INERT_TEMPLATE_AND_PARSER_SOURCE_PASS",checks_total:checks.length,checks_passed:checks.length-failures.length,failures,checks,invocations:{python_ast:0,fixture:0,controller:0,parser:0,native:0},qualification:"Source-only author comparison. Independent review, final bindings, hosted AST35 and raw Spec identity remain required."};
}
