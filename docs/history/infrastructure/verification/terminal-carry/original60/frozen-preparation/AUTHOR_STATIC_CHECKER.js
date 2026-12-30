function verifyNative60FinalBindings(input) {
  const {parent,structural,controller,inverse,globals,manifest,oldManifest,selection,plan,authority,transport,transportScript,oldTransportScript,workflow,oldWorkflow,transportInverse,fullCustody,textPin,equal}=input;
  const rows=[];
  function check(name,value){rows.push({name,pass:!!value});if(!value)throw Error(name);}
  function apply(raw,ops,reverse){for(const op of reverse?[...ops].reverse():ops){const before=reverse?op.after:op.before,after=reverse?op.before:op.after;check("Exact sequential region at "+op.offset_utf16,raw.slice(op.offset_utf16,op.offset_utf16+before.length)===before);raw=raw.slice(0,op.offset_utf16)+after+raw.slice(op.offset_utf16+before.length);}return raw;}
  check("Complete controller forward",apply(parent,inverse.operations,false)===controller);
  check("Complete controller inverse",apply(controller,inverse.operations,true)===parent);
  check("Exactly two whole-controller operations",inverse.operations.length===2);
  const boundary=inverse.operations[0].offset_utf16;
  check("Entire historical prefix exact",parent.slice(0,boundary)===controller.slice(0,boundary));
  const oldDefs=[...parent.matchAll(/^def ([A-Za-z_]\w*)\(/gm)];
  check("154 historical definitions",oldDefs.length===154);
  for(let i=0;i<oldDefs.length;i++){const start=oldDefs[i].index,end=i+1<oldDefs.length?oldDefs[i+1].index:boundary;check("Historical body "+oldDefs[i][1],parent.slice(start,end)===controller.slice(start,end));}
  const oldGlobals=[...parent.matchAll(/^([A-Za-z_]\w*)\s*=(?!=)/gm)];
  check("709 historical assignments",oldGlobals.length===709);
  for(const match of oldGlobals){const end=parent.indexOf("\n",match.index);check("Historical assignment "+match[1],parent.slice(match.index,end)===controller.slice(match.index,end));}
  const newDefs=[...controller.matchAll(/^def ([A-Za-z_]\w*)\(/gm)].slice(oldDefs.length).map(x=>x[1]);
  check("Exact seven new functions",equal(newDefs,["original59_terminal_evidence_guard","continuation60_guard","current_main_execution_authority60","offline_history_observation60","verify_current_main_evidence_ancestry60","guard60","main60"]));
  const marker="def original59_terminal_evidence_guard(";
  check("Reviewed structural function suffix remains exact",structural.slice(structural.indexOf(marker))===controller.slice(controller.indexOf(marker)));
  check("52 new assignments",Object.keys(globals).length===52);
  check("Author status disabled",globals.NATIVE60_PLAN_STATUS==="UNACTIVATED_SOURCE_ONLY_PENDING_ROOT_FREEZE");
  for(const name of ["NATIVE60_SELECTION_PIN","NATIVE60_CONTINUATION_PIN","NATIVE60_HISTORY_COMMIT_CONFIRMATION_PIN"])check(name+" unset",globals[name]===null);
  check("Authority binding",equal(authority.selection,selection.pin)&&equal(authority.continuation,plan.pin));
  check("Controller authority pin",equal(globals.NATIVE60_AUTHORITY_PIN,authority.pin));
  check("Controller transport pin",equal(globals.NATIVE60_ARCHIVE_TRANSPORT_PIN,transport.pin));
  check("Controller workflow pin",equal(globals.NATIVE60_WORKFLOW_PIN,workflow.pin));
  check("Same exact72 target IDs",equal(globals.NATIVE60_TARGETS,manifest.subjects.map(x=>x.source.git_blob)));
  check("Manifest subjects equal complete selection",equal(manifest.subjects,selection.subjects));
  check("72 subjects",manifest.subjects.length===72);
  check("449 ordered audits",manifest.subjects.reduce((n,x)=>n+x.audits.length,0)===449);
  check("891028 source bytes",manifest.subjects.reduce((n,x)=>n+x.source.bytes,0)===891028);
  check("1038 providers",manifest.providers.length===manifest.provider_count&&manifest.provider_count===1038);
  check("668678032 provider bytes",manifest.providers.reduce((n,x)=>n+x.object.bytes,0)===manifest.provider_raw_bytes&&manifest.provider_raw_bytes===668678032);
  for(const key of ["runtime","partial_artifact","stdlib_provider","limits","retained_foundation","legacy_checkout_archive","source_revision_qualification","native_owner","execution_order","activation_owner","status","repository","branch"])check("Inherited manifest field "+key,equal(manifest[key],oldManifest[key]));
  check("Only manifest inspection head remains pending",manifest.inspected_head===null);
  check("615 new custody pins",globals.NATIVE60_CUSTODY_COUNT===615&&globals.NATIVE60_ADDITIONAL_HISTORICAL_INPUT_CUSTODY.length===615);
  check("Plan custody binding",equal(plan.native59_input_custody,globals.NATIVE60_ADDITIONAL_HISTORICAL_INPUT_CUSTODY));
  check("Authority custody binding",equal(authority.native59_input_custody,plan.native59_input_custody));
  check("Transport custody binding",equal(transport.native59_input_custody,plan.native59_input_custody));
  check("2677 unique custody pins",fullCustody.length===2677&&new Set(fullCustody.map(p=>p.git_blob)).size===2677);
  for(const p of fullCustody)check("Custody full identity "+p.git_blob,/^[0-9a-f]{40}$/.test(p.git_blob)&&/^[0-9a-f]{64}$/.test(p.sha256)&&Number.isInteger(p.bytes)&&p.bytes>=0);
  check("Transport11 exact forward",apply(oldTransportScript,transportInverse.script.operations,false)===transportScript);
  check("Transport11 whole inverse",apply(transportScript,transportInverse.script.operations,true)===oldTransportScript);
  check("Workflow1 exact forward",apply(oldWorkflow,transportInverse.workflow.operations,false)===workflow.raw);
  check("Workflow1 whole inverse",apply(workflow.raw,transportInverse.workflow.operations,true)===oldWorkflow);
  check("Workflow changes only hydration route",transportInverse.script.operations.length===11&&transportInverse.workflow.operations.length===1);
  check("Workflow still only activation path",workflow.raw.includes("paths:\n      - research/checkpoints/494839-native311/ACTIVATE.json\n"));
  check("Controller identity exact",equal(textPin(controller),inverse.successor));
  return rows;
}
