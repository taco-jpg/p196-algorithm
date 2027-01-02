function reviewObjectTransport(x, identity) {
  const checks=[];
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const ok=(label,passed)=>{checks.push({label,passed:!!passed});if(!passed)throw Error(label);};
  const m=x.manifest,s=x.script,r=x.receipt,a=x.adoption,w=x.workflow;
  for(const [k,v] of [["source",r.source],["object",r.object],["outer_archive",r.compile_carrier.outer_archive],["package",r.compile_carrier.package]])ok("original "+k,eq(m[k],v));
  for(const [k,v] of [["artifact_id",r.compile_carrier.artifact_id],["artifact_name",r.compile_carrier.artifact_name],["original_head",r.compile_carrier.head],["package_member",r.compile_carrier.package_member]])ok("original "+k,m[k]===v);
  ok("original run",String(m.original_run)===r.compile_carrier.run);
  ok("original full PASS",r.status==="PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS"&&r.verification_status===r.status&&r.invocations===1);
  for(const k of ["compile","official_checker","imported_axiom_audit"])ok("original "+k+" process and exit",r.stages[k].exit_code===0&&r.stages[k].wall_timeout===false&&r.stages[k].process_created===true);
  ok("same original object before checker",r.compile_preserved_before_checker===true&&r.root_original_binding_validated===true);
  ok("Root accepted exact tuple",a.results.filter(v=>eq(v.source,m.source)&&eq(v.object,m.object)&&eq(v.receipt,m.original_receipt)).length===1);
  ok("Root run/head",String(a.run_id)===String(m.original_run)&&a.head===m.original_head);
  ok("exact script hash",eq(identity(s),m.controller));ok("exact workflow hash",eq(identity(w),m.workflow));
  const codeChecks=[
    ["no subprocess import",!/^import (subprocess|multiprocessing)|^from (subprocess|multiprocessing) /m.test(s)],
    ["no executable evaluation",!/\b(eval|exec|compile)\s*\(/.test(s)],
    ["GET only",s.includes('urllib.request.Request(url, headers=headers, method="GET")')],
    ["exact authenticated route map",s.includes('require(label in routes and url == routes[label], "authenticated_route")')],
    ["no automatic redirect",s.includes("class NoRedirect")&&s.includes("return None")],
    ["Authorization removed",s.includes('require("Authorization" not in headers, "authorization_on_signed_host")')],
    ["one signed request",s.includes('request_once(location, "signed_artifact_zip", OUTER["bytes"], False)')],
    ["no HTTP retry",s.includes('raise Stop("http_stop_" + str(row["status"]))')],
    ["no original log routes",!s.includes("/logs")&&!s.includes("/rerun")&&!s.includes("/cancel")],
    ["finite request budget",s.includes('len(REQUESTS) < LIMITS["http_requests"]')&&m.limits.http_requests===4],
    ["bounded response read",s.includes("raw = response.read(cap + 1)")],
    ["bounded gzip",s.includes('decoder.decompress(package, LIMITS["tar_bytes"] + 1)')&&s.includes('decoder.unused_data == b"" and decoder.unconsumed_tail == b""')],
    ["unique five members",s.includes('len(members) == 5 and len({x.name for x in members}) == 5')&&m.allowed_members.length===5],
    ["only exact object extracted",s.includes("stream = archive.extractfile(match[0])")&&(s.match(/archive\.extractfile\(/g)||[]).length===1],
    ["no archive filesystem extraction",!s.includes(".extractall(")&&!s.includes("archive.extract(")],
    ["no binary file writes",!/\.(write_bytes|write_text)\(/.test(s)],
    ["verify ZIP before decode",s.indexOf('exact(outer, OUTER, "outer_zip_identity")')<s.indexOf("with zipfile.ZipFile")],
    ["verify package before gzip",s.indexOf('exact(package, PACKAGE, "package_identity")')<s.indexOf("decoder = zlib.decompressobj")],
    ["verify object before emission",s.indexOf('exact(raw, OBJECT, "raw_object_identity")')<s.indexOf('"kind": "begin"')],
    ["first attempt required",s.includes('os.environ.get("GITHUB_RUN_ATTEMPT") == "1"')],
    ["sole ACTIVATE child",s.includes('len(files) == 1 and files[0].get("filename") == PREFIX + "/ACTIVATE.json"')&&s.includes('files[0].get("status") == "added"')],
    ["safe error output",s.includes('re.fullmatch(r"[a-z0-9_]+", str(exc))')&&s.includes('"bounded_transport_exception"')],
    ["ACTIVATE-only workflow",w.includes("paths:\n      - "+m.prefix+"/ACTIVATE.json")&&!w.includes("workflow_dispatch:")&&!w.includes("schedule:")],
    ["read-only Actions token",w.includes("contents: read\n  actions: read")&&!w.includes(": write")],
    ["no artifact uploader",!w.includes("upload-artifact")],
    ["immutable checkout",w.includes("actions/checkout@11bd71901bbe5b1630ceea73d27597364c9af683")],
    ["finite resources",m.limits.wall_seconds===180&&m.limits.cpu_seconds===60&&m.limits.address_space_bytes===536870912&&m.limits.tar_bytes===4194304],
    ["original object member path",x.preserve_compile_stage.includes('"object/" + record["module"].replace(".", "/") + ".olean"')&&m.object_member==="object/"+r.module.split(".").join("/")+".olean"]
  ];
  for(const [label,value] of codeChecks)ok(label,value);
  const n=Math.ceil(m.object.bytes/m.limits.chunk_bytes);ok("bounded exact chunks",n===x.expected_chunks&&n>0&&n<=m.limits.maximum_chunks&&m.object.bytes-(n-1)*m.limits.chunk_bytes===x.expected_last_chunk);
  const render=Function(x.renderer+";return renderOriginalObjectTransport;")();
  const frozen=JSON.parse(JSON.stringify(m));frozen.status="ROOT_FROZEN_FOR_ONE_TRANSPORT";frozen.distinct_root_review={git_blob:"1".repeat(40),bytes:100,sha256:"2".repeat(64)};
  const utf8=JSON.stringify(frozen,null,2)+"\n",good={static_parent:"3".repeat(40),manifest_utf8:utf8,manifest_identity:identity(utf8)};
  const out=render(good,identity);ok("eight-field typed ACTIVATE",Object.keys(out.activation).length===8&&out.path===m.prefix+"/ACTIVATE.json"&&out.native_processes_performed===0);
  const mutations=[
    ["extra input",v=>{v.extra=true;}],["short parent",v=>{v.static_parent="123";}],["zero parent",v=>{v.static_parent="0".repeat(40);}],["wrong hash",v=>{v.manifest_identity.git_blob="4".repeat(40);}],["wrong bytes",v=>{v.manifest_identity.bytes++;}]
  ];
  for(const [field,value] of [["status",m.status],["distinct_root_review",null],["artifact_id",1],["object",{}],["limits",{}],["no_proof_execution",false],["extra",true]])mutations.push(["changed manifest "+field,v=>{const z=JSON.parse(v.manifest_utf8);z[field]=value;v.manifest_utf8=JSON.stringify(z);v.manifest_identity=identity(v.manifest_utf8);}]);
  for(const [label,mutate] of mutations){const v=JSON.parse(JSON.stringify(good));mutate(v);let rejected=false;try{render(v,identity);}catch{rejected=true;}ok("typed negative "+label,rejected);}
  const allowed=u=>{const q=/^https:\/\/([^\/?#]+)([^?#]*)\?([^#]+)$/.exec(u);if(!q||q[1].includes("@"))return false;const a=q[1].toLowerCase();if(a.includes(":")&&!a.endsWith(":443"))return false;const host=a.endsWith(":443")?a.slice(0,-4):a;return [".blob.core.windows.net",".githubusercontent.com",".amazonaws.com"].some(t=>host.endsWith(t)&&host!==t.slice(1));};
  const urlFixtures=[["https://prod.blob.core.windows.net/a?sig=synthetic",true],["http://prod.blob.core.windows.net/a?sig=synthetic",false],["https://api.github.com/a?sig=synthetic",false],["https://blob.core.windows.net/a?sig=synthetic",false],["https://prod.blob.core.windows.net.evil.test/a?sig=synthetic",false],["https://u:p@prod.blob.core.windows.net/a?sig=synthetic",false],["https://prod.blob.core.windows.net:444/a?sig=synthetic",false],["https://prod.blob.core.windows.net/a",false],["https://prod.blob.core.windows.net/a?sig=synthetic#fragment",false]];
  for(let i=0;i<urlFixtures.length;i++)ok("signed redirect fixture "+(i+1),allowed(urlFixtures[i][0])===urlFixtures[i][1]);
  return {schema:"P196_EXACT_ORIGINAL_OBJECT_TRANSPORT_STATIC_CHECKS_V1",status:"ALL_PASS",check_count:checks.length,checks,typed_negative_fixtures:mutations.length,signed_redirect_fixtures:urlFixtures.length,actual_transport_executions:0,compiler_checker_executions:0,original_log_endpoint_reads:0,binary_payloads_acquired:0,qualification:"Pure-JS static metadata/guard/typed-renderer checks; no Python or transport runtime execution."};
}
