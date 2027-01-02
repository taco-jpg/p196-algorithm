function checkLiteral89RecoveryStatic(input,H) {
 const checks=[],canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x,eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),ok=(v,n)=>{checks.push({name:n,passed:!!v});if(!v)throw Error(n);};
 const T={};for(const[k,e]of Object.entries(input.texts)){ok(eq(H(e.text),e.identity),"full input "+k);T[k]=e.text;}
 const c=JSON.parse(T.config),m=JSON.parse(T.manifest),bm=JSON.parse(T.base_manifest),d=JSON.parse(T.delta),wd=JSON.parse(T.workflow_delta);
 function funcs(code){const ms=[...code.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z_0-9]*)[(:]/gm)],out={};ms.forEach((x,i)=>{const end=i+1<ms.length?ms[i+1].index:code.indexOf('if __name__ == "__main__":',x.index);out[x[1]]=code.slice(x.index,end<0?code.length:end);});return out;}
 const old=funcs(T.base_controller),now=funcs(T.controller);
 for(const n of d.literal_functions_and_classes)ok(old[n]===now[n],"literal executed guard "+n);
 ok(d.literal_functions_and_classes.length===13&&eq(d.changed_functions,["verify_activation","recover"])&&eq(d.added_functions,["unique_json_object","original_json","selected_evidence"]),"exact adaptation inventory");
 for(const n of d.changed_functions)ok(typeof now[n]==="string"&&now[n]!==old[n],"changed function "+n);
 for(const n of d.added_functions)ok(typeof now[n]==="string"&&old[n]===undefined,"new receipt-only helper "+n);
 function inverse(delta,before,after,label){ok(eq(H(before),delta.from)&&eq(H(after),delta.to),label+" endpoints");let s=before;for(const o of delta.operations){ok(s.slice(o.offset_utf16,o.offset_utf16+o.before.length)===o.before,label+" forward "+o.label);s=s.slice(0,o.offset_utf16)+o.after+s.slice(o.offset_utf16+o.before.length);}ok(s===after,label+" whole forward");for(const o of [...delta.operations].reverse()){ok(s.slice(o.offset_utf16,o.offset_utf16+o.after.length)===o.after,label+" inverse "+o.label);s=s.slice(0,o.offset_utf16)+o.before+s.slice(o.offset_utf16+o.after.length);}ok(s===before,label+" whole inverse");}
 inverse(d,T.base_controller,T.controller,"controller");inverse(wd,T.base_workflow,T.workflow,"workflow");
 ok(d.operations.length===5&&wd.operations.length===9,"bounded five/nine-span deltas");
 ok(eq(bm.controller,H(T.base_controller))&&eq(bm.workflow,H(T.base_workflow))&&eq(bm.distinct_root_review,H(T.base_root_peer)),"actual executed transport basis");
 ok(eq(m.controller,H(T.controller))&&eq(m.workflow,H(T.workflow)),"current executable identities");
 const fields=["schema","status","repository","prefix","workflow_path","controller","workflow","original_run","original_job","original_head","original_controller","artifact_id","artifact_name","outer_archive","package_member","package_bound_bytes","selected_targets","limits","readable_members","distinct_root_review","no_proof_execution","original_log_endpoint_status","output_transport"];
 ok(eq(Object.keys(m).sort(),fields.sort()),"exact twenty-three manifest fields");
 ok(m.status==="PREPARED_REQUIRES_DISTINCT_ROOT_REVIEW"&&m.distinct_root_review.status==="PENDING_DISTINCT_ROOT_REVIEW","prepared not frozen");
 for(const k of ["repository","prefix","workflow_path","original_run","original_job","original_head","original_controller","artifact_id","artifact_name","outer_archive","package_member","package_bound_bytes","selected_targets","limits","readable_members","output_transport"])ok(eq(m[k],c[k]),"manifest config "+k);
 ok(m.no_proof_execution===true&&m.original_log_endpoint_status==="CONSUMED_UNCERTAIN_NEVER_READ","forbidden original endpoint explicit");
 ok(eq(c.original_controller,H(T.original_controller)),"complete original cohort controller");
 const selectedMatch=/^SELECTED_TARGETS = (.*)$/m.exec(T.controller);ok(!!selectedMatch&&eq(JSON.parse(selectedMatch[1]),c.selected_targets),"literal six selected records");
 const rawSpec=/^TARGET_SPECS = json.loads\((.*)\)$/m.exec(T.original_controller);ok(!!rawSpec,"original target owner declaration");const os=JSON.parse(JSON.parse(rawSpec[1]));
 ok(eq(os.map((x,i)=>({index:i+1,module:x.module,source:x.source})),c.selected_targets),"all original module and full source identities");
 ok(c.selected_targets.length===6&&c.selected_targets[3].source.git_blob==="317723ae45bcec0ee9ad1ebca71a80f36ed19e46","correct current QueryData identity");
 ok(T.original_controller.includes('write_json(name + ".json", record)')&&T.original_controller.includes('"record_path": "targets/target" + str(index).zfill(3) + ".json"'),"actual entered and unentered storage owners");
 ok(T.original_controller.includes('write_json("summary.json", current_summary())')&&T.original_controller.includes('carrier = upload_package("cohort-final", paths)'),"literal original package summary phase");
 ok(c.original_run===53291752914&&c.original_job===165037542289&&c.original_head==="872844eacbb04871b3a6e04f015893e888f3900d","exact original run job head");
 ok(c.artifact_id===18465001321&&c.outer_archive.bytes===780950&&c.outer_archive.sha256==="b226d3102a1f07c1a1d16f4e09e12939231133539fa2ac944585e3708a4cad5a","exact immutable artifact pin");
 ok(c.package_member==="cohort-final.tar.gz"&&c.package_bound_bytes===c.outer_archive.bytes,"single bounded package derives identity only after pinned outer");
 const lim=c.limits;for(const k of ["http_requests","signed_redirects","http_seconds","wall_seconds","cpu_seconds","address_space_bytes","metadata_bytes","tar_bytes","chunk_bytes","maximum_chunks"])ok(lim[k]===bm.limits[k],"literal resource bound "+k);
 ok(lim.members===1024&&lim.tar_bytes===16777216&&c.readable_members.length===13,"bounded cohort metadata traversal and selected read set");
 for(const p of c.readable_members)ok(p==="summary.json"||/^(?:targets\/)?target00[1-6]\.json$/.test(p),"bounded readable member "+p);
 ok(T.controller.includes('type(artifact.get("id")) is int')&&T.controller.includes('artifact.get("digest") == "sha256:" + OUTER["sha256"]')&&T.controller.includes('wr.get("id") == ORIGINAL_RUN and wr.get("head_sha") == ORIGINAL_HEAD'),"actual artifact metadata joins");
 ok(T.controller.includes('exact(outer, OUTER, "outer_zip_identity")')&&T.controller.includes('require(len(entries) == 1, "zip_member_count")'),"whole immutable outer before single ZIP member");
 ok(T.controller.includes('decoder.unused_data == b"" and decoder.unconsumed_tail == b""')&&T.controller.includes('require(decoder.flush() == b"", "gzip_flush_output")'),"bounded original gzip EOF no trailing bytes");
 ok(T.controller.includes('item.name not in seen and item.isfile()')&&T.controller.includes('not getattr(item, "sparse", None)'),"regular unique nonsparse tar members");
 ok(T.controller.includes('if item.name in READABLE_MEMBERS:')&&T.controller.includes('require(len(raw) == item.size'),"only selected member bytes read");
 ok(!/\.extract\(|\.extractall\(|subprocess|Popen|os\.system|\bexec\(|\beval\(/.test(T.controller),"no filesystem extraction or code execution");
 ok(!/\/logs(?:[\/"?]|$)/.test(T.controller+T.workflow)&&!/"POST"|"PUT"|"DELETE"|"PATCH"/.test(T.controller),"no original log route or mutation verbs");
 for(const s of ['binding.get("run_id") == str(ORIGINAL_RUN)','binding["job_id"] == ORIGINAL_JOB','binding.get("controller") == ORIGINAL_CONTROLLER','record.get("source") == expected["source"]','len(ordered) == 7'])ok(T.controller.includes(s),"original record join "+s);
 ok(T.controller.includes('bundle = magic + len(header_raw).to_bytes(4, "big") + header_raw + b"".join(raw for _, raw in ordered)'),"unaltered original bytes concatenation");
 ok(T.controller.includes('zlib.Z_FIXED')&&c.output_transport.strategy==="Z_FIXED"&&c.output_transport.wbits===15,"fixed or stored zlib output contract");
 ok(T.controller.includes('decoded == bundle')&&T.controller.includes('exact(decoded, bundle_identity'),"complete transport-side byte roundtrip");
 ok(c.output_transport.maximum_payload_bytes===4194304&&c.output_transport.maximum_decoded_bytes===17039361&&c.output_transport.maximum_header_bytes===65536,"explicit output allocation bounds");
 ok(T.workflow.includes("timeout-minutes: 6")&&T.workflow.includes("contents: read")&&T.workflow.includes("actions: read")&&!/contents: write|workflow_dispatch|schedule:/.test(T.workflow),"read-only original push workflow");
 ok(T.workflow.includes(c.prefix+"/ACTIVATE.json")&&T.workflow.includes("python3 "+c.prefix+"/transport.py")&&T.workflow.includes("persist-credentials: false"),"distinct exact activation and runner");
 ok(T.controller.includes('len(files) == 1 and files[0].get("filename") == PREFIX + "/ACTIVATE.json"')&&T.controller.includes('files[0].get("status") == "added"'),"sole added original activation child");
 ok(T.decoder.includes("currentController="+JSON.stringify(m.controller)),"decoder binds the exact current transport controller");
 ok(T.decoder.includes("dynamic_block_outside_fixed_transport")&&T.decoder.includes("adler32_mismatch")&&T.decoder.includes("original_record_utf8_identity"),"decoder fixed format and exact output integrity");
 ok(!/\batob\(|\bTextDecoder\b|\bDecompressionStream\b|\brequire\(|\bfetch\(/.test(T.decoder),"decoder pure V8 with no unavailable or network APIs");
 const render=Function(T.renderer+";return renderLiteral89ReceiptRecoveryActivation;")(),frozen={...m,status:"ROOT_FROZEN_FOR_ONE_TRANSPORT",distinct_root_review:H("synthetic Root-review fixture only\n")},raw=JSON.stringify(frozen,null,2)+"\n",result=render(raw,"a".repeat(40)),act=JSON.parse(result.content);
 ok(result.repository_mutations===0&&result.publication_authorized===false,"renderer returns inert data only");
 ok(eq(Object.keys(act).sort(),["schema","repository","branch","static_parent","manifest","max_attempts","read_original_artifact_once","selection"].sort())&&eq(act.manifest,H(raw))&&act.max_attempts===1&&act.read_original_artifact_once===true,"exact eight-field typed activation");
 ok(eq(act.selection,{original_run:c.original_run,original_job:c.original_job,original_head:c.original_head,artifact_id:c.artifact_id,outer_archive:c.outer_archive,selected_targets:c.selected_targets}),"activation exact original selection");
 let negatives=0;for(const[name,modify,parent]of [
  ["prepared status",x=>x.status=m.status],["missing review",x=>x.distinct_root_review={status:"PENDING"}],["wrong controller",x=>x.controller={...x.controller,git_blob:"0".repeat(40)}],["changed artifact",x=>x.artifact_id++],["changed resource bound",x=>x.limits={...x.limits,http_requests:5}],["changed original head",x=>x.original_head="0".repeat(40)],["extra manifest field",x=>x.extra=true],["extra review field",x=>x.distinct_root_review.extra=true],["noninteger review bytes",x=>x.distinct_root_review.bytes=true],["numeric static parent",x=>x,123]
 ]){const x=JSON.parse(JSON.stringify(frozen));modify(x);let rejected=false;try{render(JSON.stringify(x),parent===undefined?"a".repeat(40):parent);}catch(e){rejected=true;}ok(rejected,"typed negative "+name);negatives++;}
 return{schema:"P196_LITERAL89_RECEIPT_RECOVERY_STATIC_CHECKS_V1",status:"PASS_STATIC_ONLY",checks,check_count:checks.length,typed_activation_negatives:negatives,literal_guard_functions_and_classes:13,changed_functions:2,new_receipt_helpers:3,controller_spans:5,workflow_spans:9,Python_executed:false,original_artifact_downloads:0,original_log_endpoint_calls:0,source_compiles:0,source_claims:0,ref_changes:0};
}
