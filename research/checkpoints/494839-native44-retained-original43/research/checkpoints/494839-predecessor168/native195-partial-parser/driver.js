"use strict";
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
const {performance}=require("node:perf_hooks");
const ROOT="/workspace/scratch/494839441414/runtime_native195_partial_group_parser_20261226";
const ORIGINAL="/workspace/scratch/494839441414/runtime_native195_recovery2_intake_52022936138/members/p196-native195-log-recovery2-evidence/ORIGINAL_JOB.log";
const MANIFEST="/workspace/scratch/494839441414/runtime_native195_intake_51993351261/RESTORATION.json";
const OUT=path.join(ROOT,"MATERIALIZED_GROUPS01");
const PINS={
 integrity:{git_blob:"766908e8d01b71b568aeb40d0ae83825408c7649",bytes:4667,sha256:"b40a6f69343c808981972b88c8a678f29a6822f832c60025844cdc331a12dcf8"},
 parser:{git_blob:"2a824f72c29d412e07a56c20080d13ab2138accc",bytes:13665,sha256:"607de011d1fdd32b53fe7cb073206115199633ba0e5a3b54b101e5606fee255e"},
 manifest:{git_blob:"e5b04abce6bab93c4e7291b336f759659f3e794c",bytes:1440703,sha256:"f4c8d388e108a9fd4518e8539723f9ba089fbe3543b7deaa258f9734f7240e42"},
 original:{git_blob:"6a1d251a6af180e9e2cb91afc80cfc5859d6694b",bytes:25068666,sha256:"fe9c357b3ed4aa39c73096c17d9aedaa5b7b8c55a925f5aa904fe243fa3afe8e"}
};
const started=performance.now(),deadline=started+120000,completed=[];
let progress=null,created=false,partial=null,trailingFile=null;
function requireTrue(v,m){if(!v)throw Error(m);}
function timeBound(){requireTrue(performance.now()<=deadline,"120-second extraction deadline");}
function pin(bytes){return{git_blob:crypto.createHash("sha1").update(Buffer.from("blob "+bytes.length+"\0")).update(bytes).digest("hex"),bytes:bytes.length,sha256:crypto.createHash("sha256").update(bytes).digest("hex")};}
function equalPin(a,b){requireTrue(a.bytes===b.bytes&&a.git_blob===b.git_blob&&a.sha256===b.sha256,"exact complete byte pin");}
function exactFile(name,expected){
 timeBound();const fd=fs.openSync(name,fs.constants.O_RDONLY|fs.constants.O_NOFOLLOW);
 try{const before=fs.fstatSync(fd);requireTrue(before.isFile()&&before.size===expected.bytes,"regular exact-size input");
 const bytes=fs.readFileSync(fd),after=fs.fstatSync(fd);requireTrue(after.ino===before.ino&&after.size===before.size&&after.mtimeMs===before.mtimeMs,"stable input");
 equalPin(pin(bytes),expected);timeBound();return bytes;}finally{fs.closeSync(fd);}
}
function save(name,bytes){
 timeBound();const target=path.join(OUT,name);fs.mkdirSync(path.dirname(target),{recursive:true});
 const fd=fs.openSync(target,"wx");try{fs.writeFileSync(fd,bytes);fs.fsyncSync(fd);}finally{fs.closeSync(fd);}
 const expected=pin(bytes);equalPin(pin(fs.readFileSync(target)),expected);timeBound();return{path:name,...expected};
}
function jsonBytes(value){return Buffer.from(JSON.stringify(value,null,2)+"\n");}
function main(){
 const parserBytes=exactFile(path.join(ROOT,"parser.js"),PINS.parser),integrityBytes=exactFile(path.join(ROOT,"integrity.js"),PINS.integrity);
 const manifestBytes=exactFile(MANIFEST,PINS.manifest),originalBytes=exactFile(ORIGINAL,PINS.original);
 const log=originalBytes.toString("utf8");requireTrue(Buffer.from(log,"utf8").equals(originalBytes),"lossless original UTF-8");
 const manifest=JSON.parse(manifestBytes.toString("utf8"));
 fs.mkdirSync(OUT);created=true;
 save("STARTED.json",jsonBytes({schema:"p196-native195-completed-group-extraction-start-v1",pins:PINS,driver:pin(fs.readFileSync(__filename)),
  started_at:new Date().toISOString(),original_acquisition_requests:0,source_or_Lean_invocations:0,proof_or_object_acceptance:false}));
 const H=new Function("return ("+integrityBytes.toString("utf8")+")()")();
 const parser=new Function("return ("+parserBytes.toString("utf8")+")")()(H);
 const index=parser.scan(log,"native195");partial=parser.partialGroups(log,index,manifest);timeBound();
 save("MARKERS.json",jsonBytes(index));save("COMPLETE_GROUPS_AND_TRAILING_STRUCTURE.json",jsonBytes(partial));
 if(partial.trailing_group){
  const begin=partial.trailing_group.begin.offset,charStart=log.lastIndexOf("\n",begin-1)+1;
  const byteStart=Buffer.byteLength(log.slice(0,charStart),"utf8"),bytes=originalBytes.subarray(byteStart);
  trailingFile={...save("TRAILING_GROUP_ORIGINAL.txt",bytes),start_utf16_code_unit:charStart,start_byte:byteStart,
    marker_offsets:partial.trailing_group,whole_payload_materialized:false,declared_identity_verified:false,proof_or_object_acceptance:false};
  save("TRAILING_GROUP_CUSTODY.json",jsonBytes(trailingFile));
 }
 progress=fs.openSync(path.join(OUT,"GROUPS.jsonl"),"wx");
 for(let n=0;n<partial.groups.length;n++){
  timeBound();const group=partial.groups[n],materialized=parser.materialize(log,group);timeBound();
  const data=Buffer.from(materialized.bytes);equalPin(pin(data),group.header.whole);equalPin(pin(data),materialized.pin);
  const basename={stdout:"STDOUT.txt",stderr:"STDERR.txt",original_object_envelope:"ORIGINAL_OBJECT.json"}[group.header.kind];
  requireTrue(basename&&/^[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)+$/.test(group.header.module),"confined materialized path");
  const saved=save(path.join("groups",group.header.module,basename),data);
  const row={index:n,module:group.header.module,kind:group.header.kind,file:saved,whole:group.header.whole,
    part_pins:materialized.part_pins,original_markers:{begin:group.begin,parts:group.parts,end:group.end},
    offset_unit:"UTF16_CODE_UNITS",complete_original_end:group.complete,proof_or_object_acceptance:false};
  completed.push(row);fs.writeSync(progress,JSON.stringify(row)+"\n");fs.fsyncSync(progress);
 }
 timeBound();fs.closeSync(progress);progress=null;
 const result={schema:"p196-native195-completed-group-extraction-v1",status:"COMPLETE_GROUP_BYTES_AUTHENTICATED_WITHOUT_FINAL_RESULT",
  original_log:PINS.original,manifest:PINS.manifest,parser:PINS.parser,integrity:PINS.integrity,driver:pin(fs.readFileSync(__filename)),
  elapsed_seconds:(performance.now()-started)/1000,complete_group_count:completed.length,groups:completed,
  trailing_group:trailingFile,original_final_result_present:false,artifact_only_status:"UNOBSERVED_WITHOUT_FINAL_RESULT",
  original_source_outcomes:"NOT_CLASSIFIED_BY_THIS_EXTRACTION",proof_or_object_acceptance:false,
  original_acquisition_requests:0,source_or_Lean_invocations:0};
 save("RESULT.json",jsonBytes(result));timeBound();
 process.stdout.write(JSON.stringify({status:result.status,complete_groups:completed.length,trailing_group:trailingFile?.marker_offsets?.header?.module||null,proof_or_object_acceptance:false})+"\n");
}
try{main();}catch(error){
 if(progress!==null){try{fs.fsyncSync(progress);fs.closeSync(progress);}catch(_){}}
 if(created){try{fs.writeFileSync(path.join(OUT,"FAILURE.json"),jsonBytes({schema:"p196-native195-completed-group-extraction-failure-v1",
  error:String(error.stack||error),completed_group_count:completed.length,completed_groups:completed,original_final_result_present:false,
  proof_or_object_acceptance:false,original_acquisition_requests:0,source_or_Lean_invocations:0}),{flag:"wx"});}catch(_){}}
 process.stderr.write(String(error.stack||error)+"\n");process.exitCode=1;
}
