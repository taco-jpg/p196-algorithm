"use strict";
const {H}=new Function(I.utilities.raw+";return{H};")(),checks=[];
function ck(id,pass,evidence){checks.push({id,pass:!!pass,evidence});}
function eq(id,a,b){ck(id,JSON.stringify(a)===JSON.stringify(b),{actual:a,expected:b});}
const j=r=>JSON.parse(I.files[r].raw);
for(const [r,f] of Object.entries(I.files)){eq("pin:"+r,H.textPin(f.raw),{git_blob:f.pin.git_blob,bytes:f.pin.bytes,sha256:f.pin.sha256});ck("whole:"+r,f.pin.full_readback,f.pin.git_blob);}
const d=j("dependency"),a=j("sourceArchive"),c=j("commands"),b=j("ownerBindings"),h=j("historicalInput");
const old=h.a6_acceptance.modules.find(x=>x.module===d.dependency.module);
eq("only-target",d.target.module,"P196.Direct196Nongrowth.FourEarlierPredecessors");
eq("scope",[d.scope.targetModules,d.scope.publicEndpoints,d.scope.auditArguments,d.scope.projectDependencies],[1,3,8,1]);
eq("provider",d.dependency.module,"P196.Agent104P620Witness.PrefixInverse");
eq("provider-object",d.dependency.object,old.members.object);eq("provider-trace",d.dependency.trace,old.members.trace);
for(const [name,rows] of [["a6Identity",j("a6Identity").coverage],["a6Closure",j("a6Closure").records]]){const q=rows.find(x=>x.module===d.dependency.module);eq(name+"-object",q.object_sha256,old.object_sha256);eq(name+"-key",q.kernel_key,old.accepted_key);}
eq("compiler",d.runtime.compiler.sha256,j("runtimeRebind").executable_sha256);
eq("checker",d.runtime.kernelChecker.sha256,h.runtime.checker_sha256);
eq("runtime-manifest",d.runtime.runtimeManifestSHA256,j("historicalRuntimeReceipt").manifest_sha256);
eq("runtime-export",d.runtime.runtimeExportReceiptSHA256,j("historicalRuntimeReceipt").export_receipt_sha256);
eq("stages",c.stages.map(x=>x.id),["compile","replay","audit"]);
eq("compile-options",c.stages[0].argv.slice(1,4),j("historicalCompileCommand").command.slice(1,4));
eq("replay-options",c.stages[1].argv.slice(1,2),j("historicalReplayCommand").command.slice(1,2));
eq("replay-target",c.stages[1].argv[2],d.target.module);
eq("audit-options",c.stages[2].argv.slice(1,3),j("historicalAuditCommand").command.slice(1,3));
eq("axioms",c.allowedAxioms,h.allowed_axioms);
eq("null-native-bindings",Object.entries(d.nativePlan).filter(([k])=>!["stages","commandEvidence"].includes(k)).map(([,v])=>v),Array(9).fill(null));
eq("inactive",[b.selectedOwner,b.activation,b.executionAuthorized,b.oldBudgetReset,c.limits],[null,null,false,false,null]);
eq("route-unbound",d.runtime.currentExecutionRoute,null);
eq("no-binaries",a.binaryObjectsIncluded,false);
eq("archive-roles",a.files.map(x=>x.role),["selected_source","selected_full_imported_audit","accepted_source_provenance_only"]);
for(const f of a.files)eq("archive:"+f.path,H.textPin(f.content),{git_blob:f.pin.git_blob,bytes:f.pin.bytes,sha256:f.pin.sha256});
eq("source",a.files[0].pin.git_blob,"a17298160712ce5c8aeebb10cc6d7ee3721e2556");
eq("audit",a.files[1].pin.git_blob,"3b84586579099d5cf4ceaaf39f58240f157c3aaf");
const py=I.files.materializer.raw;ck("no-process-api",!/\bsubprocess\b|\bPopen\b|os\.system|os\.exec|urllib|requests/.test(py),"Materializer launches no subprocess.");
ck("exclusive-writes",py.includes('path.open("xb")')&&py.includes("not isolated_root.exists()"),"No reset/overwrite.");
ck("owner-required",py.includes('binding["selectedOwner"] in (365, 390)')&&py.includes('"queueReconciliation"'),"Existing365/390 only.");
eq("no-execution",[I.nativeProcesses,I.materializerInvocations,I.acceptedProofReplays,I.hostFailure.leanExecuted,I.hostFailure.repeatProbe],[0,0,0,false,false]);
const findings=["Only a172/3b84 is selected; no other target is launched.","Accepted PrefixInverse identities and A6 keys agree.","Historical runtime36 compiler compatibility is retained.","Historical checker command is exactly -v MODULE.","Three command stages are isolated to this module and its audit.","Current execution/copy authority remains unbound.","No historical budget is reset or reused as a fresh allowance.","No binary/archive is acquired.","Provider is copy-only; no old proof replay.","The host failure is preserved before process creation.","Materializer is unexecuted and launches no process.","Native owner must supply current route and queue/budget authority."];
return {schema:"p196-four-earlier-native-preparation-check-report-v1",status:checks.every(x=>x.pass)?"PASS_INACTIVE_PREPARATION_ROUTE_UNBOUND":"FAIL",checks:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,findings:findings.length,observations:findings,checksDetail:checks,native:0,task:I.task};