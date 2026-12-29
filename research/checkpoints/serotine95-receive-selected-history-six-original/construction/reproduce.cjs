"use strict";
const fs=require("fs"),path=require("path"),cp=require("child_process"),{H}=require("./hash_runtime.cjs");
const dir=__dirname,root=path.join(dir,".."),read=p=>fs.readFileSync(path.join(root,p),"utf8"),cfg=JSON.parse(read("construction/CONFIG.json")),manifest=JSON.parse(read("construction/INPUT_REFERENCES.json"));
const refs={};for(const r of manifest.references){const p=cp.spawnSync("git",["show",r.commit+":"+r.path],{encoding:"utf8",maxBuffer:8*1024*1024});if(p.status!==0)throw Error("Missing exact Git input "+r.key);if(JSON.stringify(H(p.stdout))!==JSON.stringify(r.pin))throw Error("Input pin "+r.key);refs[r.key]={text:p.stdout,pin:r.pin,origin:{commit:r.commit,path:r.path}};}
const delta=JSON.parse(read("CONTROL_DELTA.json")),cd=JSON.parse(read("CASE_CONSTRUCTION_DELTA.json"));
function apply(s,frames){for(const f of frames){if(s.split(f.before).length-1!==f.count)throw Error("Frame "+f.id);s=s.split(f.before).join(f.after);}return s;}
const receiver=apply(refs["baseline/receive_originals.py"].text,delta.receiver.frames),workflow=apply(refs["baseline/workflow_candidate.yml.txt"].text,delta.workflow.frames),constructor=apply(refs["baseline/construction/build_case.cjs"].text,cd.frames);
if(receiver!==read("receive_originals.py")||workflow!==read("workflow_candidate.yml.txt")||constructor!==read("construction/build_case.cjs"))throw Error("Complete executable derivation");
const serde=require("./serialization.cjs"),built=require("./build_packet.cjs").buildPacket(refs,cfg,{H,serde,buildCase:require("./build_case.cjs").buildCase,receiver,workflow,constructor,receiverFrames:delta.receiver.frames,workflowFrames:delta.workflow.frames,constructorFrames:cd.frames});
for(const[p,s]of Object.entries(built.files))if(s!==read(p))throw Error("Complete reconstructed packet "+p);
const result=require("../source_checks/check_current.cjs").verify({files:built.files,refs,cfg,built:built.built,metadata:JSON.parse(read("source_checks/ACTUAL_GIT_METADATA.json"))},serde);
process.stdout.write(JSON.stringify(result,null,2)+"\n");if(result.checks_failed)process.exitCode=1;
