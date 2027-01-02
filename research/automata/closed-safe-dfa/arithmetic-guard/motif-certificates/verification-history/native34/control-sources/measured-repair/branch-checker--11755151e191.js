/* Exact extracted frozen Python predicate, evaluated with bounded pure JSON semantics; no controller entry. */
function checkNative33MeasuredProviderBranch(d,H){
 const checks=[],findings=[],eq=(name,a,b)=>{const pass=H.equal(a,b);checks.push({name,pass});if(!pass)findings.push({check:name});};
 for(const [key,w] of Object.entries(d)){if(w&&w.pin&&typeof w.raw==="string"){eq("whole immutable input "+key,H.textPin(w.raw),w.pin);if(w.data!==undefined)eq("whole JSON input "+key,JSON.parse(w.raw),w.data);}}
 const label="First189 complete provider rows literal plus three exact source/type-qualified object rows";
 const pattern=/    require\(providers33\["schema"\][\s\S]*?"First189 complete provider rows literal plus three exact source\/type-qualified object rows"\)/g;
 function extract(text){const matches=[...text.matchAll(pattern)];if(matches.length!==1)throw Error("Exactly one measured assertion");const block=matches[0][0],tail=',\n        "'+label+'")';if(!block.endsWith(tail))throw Error("Exact assertion label");return{block,predicate:block.slice("    require(".length,-tail.length),at_utf16:matches[0].index};}
 const before='{"prior185":providers32["binary_full_readback"],"native32":adoption32["binary_full_readback"]}',after='{"prior189":providers32["binary_full_readback"],"native32":adoption32["binary_full_readback"]}';
 eq("one exact wrong outer-key occurrence",d.controller.raw.split(before).length-1,1);
 const repaired=d.controller.raw.replace(before,after);
 eq("complete one-key repaired controller",d.repaired_controller.raw,repaired);
 const old=extract(d.controller.raw),fresh=extract(d.repaired_controller.raw);
 eq("only the exact dictionary key changes in the extracted assertion",fresh.block,old.block.replace(before,after));
 const env={providers33:d.actual192.data,providers32:d.actual189.data,adoption32:d.adoption32.data,m:d.manifest.data,EXPECTED_COUNTS:d.manifest.data.counts};
 function value(raw){
  const text=raw.trim();
  if(/^"(?:[^"\\]|\\.)*"$/.test(text))return JSON.parse(text);
  if(/^[0-9]+$/.test(text))return Number(text);
  const json=text.match(/^json\.loads\(r"""([\s\S]*)"""\)$/);if(json)return JSON.parse(json[1]);
  const len=text.match(/^len\(([\s\S]*)\)$/);if(len){const a=value(len[1]);if(!Array.isArray(a)&&typeof a!=="string")throw Error("JSON sequence length");return a.length;}
  if(text==='sum(row["object"]["bytes"] for row in providers33["providers"])')return env.providers33.providers.reduce((n,row)=>{if(!Number.isSafeInteger(row.object.bytes))throw Error("Exact integer object byte count");return n+row.object.bytes;},0);
  const dict=text.match(/^\{"(prior185|prior189)":(providers32\["binary_full_readback"\]),"native32":(adoption32\["binary_full_readback"\])\}$/);
  if(dict)return{[dict[1]]:value(dict[2]),native32:value(dict[3])};
  const ref=text.match(/^([A-Za-z_][A-Za-z_0-9]*)([\s\S]*)$/);if(!ref||!Object.prototype.hasOwnProperty.call(env,ref[1]))throw Error("Unsupported expression in measured JSON-only Python predicate: "+text);
  let result=env[ref[1]],rest=ref[2];
  while(rest){
   const key=rest.match(/^\[("(?:[^"\\]|\\.)*")\]/);if(key){const k=JSON.parse(key[1]);if(!Object.prototype.hasOwnProperty.call(result,k))throw Error("Missing exact key "+k);result=result[k];rest=rest.slice(key[0].length);continue;}
   const slice=rest.match(/^\[([0-9]*):([0-9]*)\]/);if(slice){if(!Array.isArray(result))throw Error("Exact array slice");result=result.slice(slice[1]?Number(slice[1]):0,slice[2]?Number(slice[2]):undefined);rest=rest.slice(slice[0].length);continue;}
   throw Error("Unsupported exact JSON selector "+rest);
  }
  return result;
 }
 function run(extracted){
  const clauses=extracted.predicate.split(/\s+and\s+/);
  if(clauses.length!==11)throw Error("Measured assertion has eleven conjuncts");
  const rows=clauses.map((clause,index)=>{const parts=clause.split(/\s+==\s+/);if(parts.length!==2)throw Error("Exact equality-only assertion conjunct");const left=value(parts[0]),right=value(parts[1]);return{index,expression:clause,left_value:H.textPin(JSON.stringify(left)),right_value:H.textPin(JSON.stringify(right)),equal:H.equal(left,right)};});
  return{predicate:extracted.predicate,predicate_pin:H.textPin(extracted.predicate),conjuncts:rows,value:rows.every(x=>x.equal),false_conjuncts:rows.filter(x=>!x.equal).map(x=>x.index)};
 }
 const oldResult=run(old),newResult=run(fresh);
 eq("the actual old Python predicate semantics is false",oldResult.value,false);
 eq("only the final custody-key conjunct fails",oldResult.false_conjuncts,[10]);
 eq("the exact one-key successor predicate semantics is true",newResult.value,true);
 eq("no successor conjunct fails",newResult.false_conjuncts,[]);
 for(let i=0;i<10;i++)eq("literal unaffected complete conjunct "+i,newResult.conjuncts[i],oldResult.conjuncts[i]);
 eq("actual current outer custody keys",Object.keys(env.providers33.binary_full_readback),["prior189","native32"]);
 eq("complete historical prior189 custody record literal",env.providers33.binary_full_readback.prior189,env.providers32.binary_full_readback);
 eq("nested earlier prior185 key remains literal",Object.keys(env.providers32.binary_full_readback),["prior185","native31"]);
 eq("complete current native32 custody record literal",env.providers33.binary_full_readback.native32,env.adoption32.binary_full_readback);
 eq("saved failure exact assertion",d.failure.data.message,label);
 eq("saved failure has no consumed marker",d.failure.data.consumed_markers,[]);
 eq("saved failure is controller RuntimeError",d.failure.data.error_type,"RuntimeError");
 eq("exact three original evidence members",d.inventory.data.files.map(x=>x.path),["ACTIVATE.json","ACTIVATION_CUSTODY.json","CONTROLLER_FAILURE.json"]);
 eq("exact evidence bytes",d.inventory.data.total_bytes,3619);
 eq("saved failure member pin",d.inventory.data.files.find(x=>x.path==="CONTROLLER_FAILURE.json").pin,d.failure.pin);
 const main=d.controller.raw.slice(d.controller.raw.indexOf("\ndef main():\n"));
 const order=["activation_guard()","m, providers = validate_inputs()","preflight = publish_blob(","ready = restore_qualified(","lean = install_runtime(","for index, target in enumerate(","receipt = invoke_original_guard("].map(x=>main.indexOf(x));
 eq("complete original controller ordering places validation before restore/runtime/source loop",order.every((x,i)=>x>=0&&(!i||x>order[i-1])),true);
 eq("fresh fixed source identity count",d.manifest.data.build_order.length,5);
 eq("fresh fixed complete public types",d.manifest.data.counts.public_types,14);
 eq("fresh fixed ordered audits",d.manifest.data.counts.ordered_audits,14);
 const z=d.controller_inverse.data;
 eq("whole controller inverse before",z.before_utf8,d.controller.raw);eq("whole controller inverse after",z.after_utf8,d.repaired_controller.raw);
 eq("whole controller inverse before pin",z.before,d.controller.pin);eq("whole controller inverse after pin",z.after,d.repaired_controller.pin);
 let f=z.before_utf8;for(const e of z.ordered_edits){eq("exact inverse forward slice",f.slice(e.at_utf16,e.at_utf16+e.before.length),e.before);f=f.slice(0,e.at_utf16)+e.after+f.slice(e.at_utf16+e.before.length);}eq("whole forward reproduction",f,d.repaired_controller.raw);
 let b=z.after_utf8;for(const e of [...z.ordered_edits].reverse()){eq("exact inverse reverse slice",b.slice(e.at_utf16,e.at_utf16+e.after.length),e.after);b=b.slice(0,e.at_utf16)+e.before+b.slice(e.at_utf16+e.after.length);}eq("whole reverse reproduction",b,d.controller.raw);
 return{schema:"P196_NATIVE33_MEASURED_PROVIDER_BRANCH_SEMANTIC_CHECKS_V1",status:findings.length?"OPEN_FINDINGS":"CLOSED_EXACT_MEASURED_BRANCH_OLD_FALSE_SUCCESSOR_TRUE",subject:{controller:d.controller.pin,repaired_controller:d.repaired_controller.pin,manifest:d.manifest.pin,actual189:d.actual189.pin,actual192:d.actual192.pin,adoption32:d.adoption32.pin,failure:d.failure.pin},comparisons:checks.length,findings,checks,original:oldResult,successor:newResult,evaluation_method:"The complete assertion is extracted from the actual frozen Python controller. Its exact eleven equality conjuncts are evaluated over the whole immutable JSON values using a bounded JSON-only Python-expression semantics evaluator: dictionary/list equality, key access, array slicing, len, integer sum and json.loads. No replacement nominal authority predicate is substituted; unsupported expressions abort. No Python or controller entry is executed.",execution:{native_invocations:0,source_invocations:0,type_invocations:0,provider_invocations:0,observer_invocations:0,adopter_invocations:0,original_endpoint_requests:0,publisher_invocations:0,ref_actions:0},qualification:"The same five source and type identities remain untouched. This is a measured controller-metadata repair only; Root supplies the separate original33 zero-entry closure and owns any fresh Native34 activation."};
}
