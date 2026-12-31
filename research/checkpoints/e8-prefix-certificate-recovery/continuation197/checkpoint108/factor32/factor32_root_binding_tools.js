function factor32RootBindingTools(pin) {
"use strict";
const TEMPLATE_PINS={"generation_control":{"git_blob":"e5d732bc9df78e639057086284b5b23234fffa7c","bytes":6553,"sha256":"7122246818fda62d7e88a6812281572033730f98229417b1c0a9f92a7ac8a610"},"generation_runner":{"git_blob":"bf2829cf0ac23aaeffce29c6fa09bc92849aa318","bytes":23592,"sha256":"94817c8493d9d73cefc223c1837639e48d8900df9a40be6d0733c125fe4511af"},"generation_authorization":{"git_blob":"fe1f5cb57bb9bf3b629dc3ce91c2131c57ee4a1b","bytes":1495,"sha256":"1e0419003df88cc21dbbe1364086c80d82f02b798418c4e0215a0b35d05b9a2c"},"generation_activation":{"git_blob":"62b39e34b816b61eb20a5797b1bb61677e8c4bbe","bytes":907,"sha256":"7e0771aab6d945524ff97c4214d83fd21911b22d28a9e35ecfc6841d68ee7b0c"},"generation_workflow":{"git_blob":"dcbe39614fb634e1e994ce3fbfabe8085a7dc47b","bytes":22533,"sha256":"dddf1bb8b602f9e5253335c2034535501d4e8e48f1cad8029b8eb1a3eb16a480"},"contract":{"git_blob":"1f6fde3400213882fb260e638832e5ea57007883","bytes":7638,"sha256":"797344ce72529ab58c96d8b7960be3fcaa34760d8cafab40e63d7f3f350ddd0d"},"config":{"git_blob":"e0304e9ea6d54e5c66b8f545cc46a656735257cf","bytes":420,"sha256":"f8060515a730d335610d35f27e2edbdd4e4f569f9917fbc7fb887a816303932f"},"solver_runner":{"git_blob":"79c7ce4c00166cfe56dcb5e986e4e6a956ba8624","bytes":50903,"sha256":"624f8b8454c58411d15693ad0a64e99651ca0b7978156e4aabc9f75636985c98"},"solver_descriptor":{"git_blob":"f0d54ebf2fcfce70ce546cc48e6f7963c43c8403","bytes":21117,"sha256":"aa1ffe71b870d3a02586c030d34260f3c0a2eccae832e353192d5a14cfe18d2b"},"solver_reservation":{"git_blob":"f0dfd494771b40036ab6c65cf2711a2b948464e1","bytes":1297,"sha256":"bf53bd263d856462a4f9ca9c5a8ca4f60408f6775cc4cf7c50dc35ee10c7718c"},"solver_authorization":{"git_blob":"b490a2b14461e98a4a1297c0dff4080baa466194","bytes":8879,"sha256":"aa73f6e70b4b9d78f885edf1dc6b74fc7cba1b3df28d49927406b53785b00e33"},"solver_activation":{"git_blob":"d1f925a7234fe938637c08aa4688e4c1c374147d","bytes":971,"sha256":"d13d6e69aec9790034ab87790fdab44914ea3337c1c7aa47d3b0ccdd06caa07f"},"solver_workflow":{"git_blob":"622e0d8f1f318e0227663aa2a1b2ddf21094608e","bytes":26090,"sha256":"bf22ecd95507272ebb2a9b21c04f910869b5d7eb459a4c7dac4787d43de34583"},"solver_transport":{"git_blob":"3c6f66f04bc08976bd5714f2aebf2541605f25d9","bytes":12985,"sha256":"0dc145f69c52c27b510e10a30d321e22b5a6f6c600c09a9017e5cb89bbd4dfba"},"solver_bootstrap":{"git_blob":"fa51cc1f7a47337b13bf9e6e1a1953d4ef296bc9","bytes":6452,"sha256":"a2c6bc525db80f003f2526bd405ba5fa2f3ee70b2f89c86e35e019eb1cf074c9"}};
const SPEC={"schema":"p196.local-factor.solver-spec.v1","attempt_id":"r32-u0-t240-terminal12-family-local-factor-cadical-original01","generation_attempt_id":"r32-u0-t240-terminal12-family-local-factor-inputs-original01","configuration":{"git_blob":"e0304e9ea6d54e5c66b8f545cc46a656735257cf","bytes":420,"sha256":"f8060515a730d335610d35f27e2edbdd4e4f569f9917fbc7fb887a816303932f"},"scope":{"depth":32,"u":0,"period":240,"initial_width":66,"width_schedule":[66,65,65,66],"all_mass_classes":true,"head_filter":null,"lap_distinctness_filter":null,"terminal_family":{"git_blob":"b8d72ecad630187dce7d0ad5412ad4e48847555d","bytes":6612,"sha256":"42baf14084585bf8af9764339f02afee19a8d6e80c6a3804db1f188674de1abb"},"all_240_terminal_bits_retained":true,"all_60_fin16_codes_per_layer":true,"canonical_pruning":false},"sources":{"encoder":{"git_blob":"29d6eed0150d687e2a05c0031798ee50e737d0b6","bytes":11072,"sha256":"40714144bcea78f56c7c5444e48fc4ba15d16186d59364e51fd0f69e9d7265c5"},"validator":{"git_blob":"1fb1e8cd6454e6b00f1c52e57c75a07c77edf35b","bytes":30376,"sha256":"6600b1199add117d13d71a41653bbdc7a64175af0986aace9ee5f6c552258e02"},"renderer":{"git_blob":"4570613d1c6c594098052ddf7ea68889c77b70a4","bytes":14944,"sha256":"3e48bbb85f014cd062ee55bcc90734671f1d504b08d0aa03bf6e9a2b5738173b"},"mapChecker":{"git_blob":"ce2e80d7f3e346e62d25a48f1d36045ddf2bf34a","bytes":5180,"sha256":"b5b695e899e68964834a2177af3bed403fc4e98cd33c4b691dab0d3c12599e7d"}},"suppliers":{"originalEncoder":{"git_blob":"142f72f5136450cf9b83c9b158374949b106e5fa","bytes":3928,"sha256":"77f6ee9917887d0b68711f5cea2e77354350b68ebe2dbbc466a4ba9e32879bfe"},"originalMap":{"git_blob":"3ee40d62abf8e3d1b5e01994ea5ea78869a9e0a8","bytes":2659,"sha256":"6bc40f61db41ec159217fa1cb78380d3ae7cafc590039c7601badeffd8fce263"},"donorPorts":{"git_blob":"f11a3e71e70cce35020e5bf55aada6f1f578d31a","bytes":642,"sha256":"e13558b33243d7a64eed2a4f145e4d471aceb2d70da85d3598e3626e1450d6b4"},"transfer112":{"git_blob":"7fedbfc765179d34d5cfc79f588f02b4148b89b3","bytes":20941,"sha256":"7f18eba3f70d5c8db97215e96b71fdaa58ded36610990ed71702cd05befb2ed2"},"groups113":{"git_blob":"bb53672c1b07626091f6b36a367bc625e2d9e890","bytes":18164,"sha256":"4d2e9b8294504c09f9b7e24ab3174aa6d5a115f050ad05250cf243ac4fb399af"},"recurrence115":{"git_blob":"86be1eab703c065825400a4e743263fec69409c1","bytes":9344,"sha256":"d7f96b1cfff967d9c3dff5680c43349aec1e77f2e8694c518f84856d529d1d3c"},"finiteCycle":{"git_blob":"6d0bc0b84341673c4cecc8a0c10949d0c720fc88","bytes":7751,"sha256":"e1c053381286c89e948fae204cebb89cd584671f914c69366bcdfa002d3dcb8b"},"terminalPorts":{"git_blob":"b8d72ecad630187dce7d0ad5412ad4e48847555d","bytes":6612,"sha256":"42baf14084585bf8af9764339f02afee19a8d6e80c6a3804db1f188674de1abb"},"terminalInner":{"git_blob":"1d8613b45d594a9cb5b038012754b1d46a15867c","bytes":8854,"sha256":"6b9150b7df647353f953db1e8b6d74d603c3f57228d41e7e6847756bfcbc3984"},"compactCheck":{"git_blob":"19dcdb4fb9271027e10d1f5d404f9959a9a091ca","bytes":3095,"sha256":"02803638ee53a5968507190a67f1aee12b700a776ace4a30fb04173c18db1c04"},"originalStep":{"git_blob":"d2c888cec5a9411b836893703f92c9a27cf2b0f2","bytes":4820,"sha256":"ece11bd7ad2b56e7d148554a22bb16d006280de7c55a4e7231d06c7b759964f4"},"originalPort":{"git_blob":"8f3609eb62cc4fafe97bfe652914bc92d337d4fd","bytes":3565,"sha256":"33c236ea7c75c95deb8aed399ca1999705a7c11aa21a404d74d8f650652ff976"}},"static_inputs":{"encoder":{"name":"local_factor_cnf.cjs","pin":{"git_blob":"29d6eed0150d687e2a05c0031798ee50e737d0b6","bytes":11072,"sha256":"40714144bcea78f56c7c5444e48fc4ba15d16186d59364e51fd0f69e9d7265c5"}},"validator":{"name":"local_factor_validate.py","pin":{"git_blob":"1fb1e8cd6454e6b00f1c52e57c75a07c77edf35b","bytes":30376,"sha256":"6600b1199add117d13d71a41653bbdc7a64175af0986aace9ee5f6c552258e02"}},"map_checker":{"name":"local_factor_original_map_check.cjs","pin":{"git_blob":"ce2e80d7f3e346e62d25a48f1d36045ddf2bf34a","bytes":5180,"sha256":"b5b695e899e68964834a2177af3bed403fc4e98cd33c4b691dab0d3c12599e7d"}},"renderer":{"name":"local_factor_certificate.py","pin":{"git_blob":"4570613d1c6c594098052ddf7ea68889c77b70a4","bytes":14944,"sha256":"3e48bbb85f014cd062ee55bcc90734671f1d504b08d0aa03bf6e9a2b5738173b"}},"config":{"name":"CONFIG.json","pin":{"git_blob":"e0304e9ea6d54e5c66b8f545cc46a656735257cf","bytes":420,"sha256":"f8060515a730d335610d35f27e2edbdd4e4f569f9917fbc7fb887a816303932f"}},"scope":{"name":"SCOPE.json","pin":{"git_blob":"e30d2f8f43db1837599df1e48be3ba0196ab3387","bytes":35125,"sha256":"60885db9047c315c7f08446d67c9f8330f1102eb1354657416a52c5549d6e596"}},"source_author":{"name":"SOURCE_AUTHOR.json","pin":{"git_blob":"f9ea5fed3e5559d71aa4534adbd361d8d4298644","bytes":278211,"sha256":"355553cd4da0479e2d7ed47882057f3cbf3d7e67f3be4d45132aad49f942c27b"}},"contract_template":{"name":"CONTRACT_TEMPLATE.json","pin":{"git_blob":"1f6fde3400213882fb260e638832e5ea57007883","bytes":7638,"sha256":"797344ce72529ab58c96d8b7960be3fcaa34760d8cafab40e63d7f3f350ddd0d"}},"recurrence_receipt":{"name":"RECURRENCE115_RECEIPT.json","pin":{"git_blob":"de2217a96873cdcf8bd6fd8a9851a219d3c508c7","bytes":34976,"sha256":"c4dd2cccd88fbae35e32d37f4d01d54726a9a8ac8b5974c6548d686ac6909bd4"}},"registry":{"name":"REGISTRY115.json","pin":{"git_blob":"7e31a29a329778d193a6198cf2704e63a601f4a6","bytes":13835,"sha256":"59848c8b12bf9e264949071754ba9935413c910d51b2b6847a131d46be41d025"}}},"application_peer":{"git_blob":"ccec14f6e9460a518f75801abde538821eef0ed9","bytes":29965,"sha256":"b5033cb805b230af749b0500ef097bdb26502f2b2f287cfb6cd6357ee7546f6a"},"generation_wrapper_peer":{"git_blob":"bd48c44b2d2244a31c1d3a54b2650719fcfda5a8","bytes":53690,"sha256":"ec52fb3ddd9fc543b6f3c41fd29318f986a277df9ce3ee3b11bd198b916ee51a"},"solver":{"artifact_id":17786433755,"original_run_id":51633588102,"manifest":{"git_blob":"fe59cc889495bd7c2e6adbab6080b03d8fcdf431","bytes":1755326,"sha256":"7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"},"manifest_row":{"path":"runtime/toolchain/bin/cadical","kind":"regular_file","mode":493,"bytes":1405384,"sha256":"3c7d860b0492309be6ebb54d60e68841a06d2cf92e833ef033d13aa666e1a80c"},"authority":"Existing exact tools-only runtime custody; its old grants are consumed and supply no new execution authority."},"calls":{"maximum_solver_calls":1,"maximum_decoder_calls":1,"maximum_map_checker_calls":1,"maximum_original80_map_calls":3,"maximum_renderer_calls":1,"maximum_encoder_calls":0,"maximum_native_proof_calls":0},"runtime_policy":{"same_generation_node_python_bytes":true,"solver_version_probes":0,"lean_version_probes":0,"provider_builds":0,"provider_replays":0},"selected_filters":[],"scope_claim":"Fixed depth32/u0/Time240/full terminal family only; no global exclusion or least-period claim."};
const INPUT_NAMES={"encoder":"local_factor_cnf.cjs","validator":"local_factor_validate.py","map_checker":"local_factor_original_map_check.cjs","renderer":"local_factor_certificate.py","config":"CONFIG.json","scope":"SCOPE.json","source_author":"SOURCE_AUTHOR.json","contract_template":"CONTRACT_TEMPLATE.json","recurrence_receipt":"RECURRENCE115_RECEIPT.json","registry":"REGISTRY115.json","cnf":"INPUT.cnf","encoding":"ENCODING.json","readback":"READBACK.json","preparation":"PREPARATION.json","data_custody":"DATA_CUSTODY.json","encoder_result":"ENCODER_RESULT.json","generation_result":"GENERATION_RESULT.json","qualified_contract":"QUALIFIED_CONTRACT.json","generation_control":"GENERATION_CONTROL.json","generation_peer":"GENERATION_PEER.json","generation_runtime":"GENERATION_RUNTIME.json","generation_manifest":"GENERATION_OUTPUT_MANIFEST.json","node_binary":"node.original","python_binary":"python.original"};

function need(ok,message){if(!ok)throw Error(message);}
function own(o,k){return Object.prototype.hasOwnProperty.call(o,k);}
function obj(x){return x!==null&&typeof x==="object"&&!Array.isArray(x);}
function integer(x){return Number.isSafeInteger(x);}
function validPin(p){return obj(p)&&Object.keys(p).sort().join(",")==="bytes,git_blob,sha256"&&integer(p.bytes)&&p.bytes>=0&&/^[0-9a-f]{40}$/.test(p.git_blob)&&/^[0-9a-f]{64}$/.test(p.sha256);}
function equal(a,b){if(a===b)return true;if(Array.isArray(a)||Array.isArray(b))return Array.isArray(a)&&Array.isArray(b)&&a.length===b.length&&a.every((x,i)=>equal(x,b[i]));if(obj(a)&&obj(b)){const ka=Object.keys(a).sort(),kb=Object.keys(b).sort();return equal(ka,kb)&&ka.every(k=>equal(a[k],b[k]));}return false;}
function clone(x){return JSON.parse(JSON.stringify(x));}
function json(x){return JSON.stringify(x,null,2)+"\n";}
function read(raw,label){need(typeof raw==="string",label+" original whole text required");try{return JSON.parse(raw);}catch(e){throw Error(label+" invalid original JSON: "+e.message);}}
function exactPin(raw,wanted,label){need(validPin(wanted)&&equal(pin(raw),wanted),label+" whole original pin");return wanted;}
function template(T,key){need(obj(T)&&typeof T[key]==="string","missing frozen template "+key);exactPin(T[key],TEMPLATE_PINS[key],key);return T[key];}
function replaceOne(raw,before,after,label){need(before.length>0&&raw.split(before).length===2,label+" unique literal span");return {text:raw.replace(before,after),inverse:{label,before,after,count:1}};}
function replaceJsonSpan(raw,prefix,value,label){const at=raw.indexOf(prefix);need(at>=0&&raw.indexOf(prefix,at+1)<0,label+" unique JSON prefix");const from=at+prefix.length,to=raw.indexOf("''')",from);need(to>=from,label+" JSON closing delimiter");const before=raw.slice(from,to),after=JSON.stringify(value);JSON.parse(before);return {text:raw.slice(0,from)+after+raw.slice(to),inverse:{label,before,after,count:1,prefix}};}
function collect(files){return {files,pins:Object.fromEntries(Object.entries(files).map(([k,v])=>[k,pin(v)]))};}
function rootFacts(f){need(obj(f)&&f.owner==="/root"&&typeof f.grant_ref==="string"&&f.grant_ref.trim(),"explicit fresh Root authority required");need(/^[0-9a-f]{40}$/.test(f.parent_commit||""),"actual later parent required");need(typeof f.budget_raw==="string"&&typeof f.source_peer_raw==="string","actual later original ledger/peer text");const b=read(f.budget_raw,"BUDGET_BEFORE");need(b.original_seconds===19800&&b.reserved_unmeasured_seconds===1281&&Array.isArray(b.active_original_reservations)&&b.active_original_reservations.length===0,"prior holds must be sealed in unchanged original ledger");need(integer(b.next_remaining_seconds)&&b.next_remaining_seconds>0&&f.reserved_seconds===b.next_remaining_seconds,"explicit hold equals actual remaining allowance");return {budget:b,budgetPin:pin(f.budget_raw),peerPin:pin(f.source_peer_raw)};}
function safePath(s){return typeof s==="string"&&s.length>0&&!s.startsWith("/")&&!s.includes("\\")&&!s.includes("\0")&&s.split("/").every(x=>x!==""&&x!=="."&&x!=="..");}
function utf8(bytes){let out=[],piece="";for(let i=0;i<bytes.length;){let c=bytes[i++],p,n;if(c<0x80){p=c;n=0;}else if(c>=0xc2&&c<=0xdf){p=c&31;n=1;}else if(c>=0xe0&&c<=0xef){p=c&15;n=2;}else if(c>=0xf0&&c<=0xf4){p=c&7;n=3;}else throw Error("invalid UTF8 leading byte");const first=i;for(let j=0;j<n;j++){need(i<bytes.length&&(bytes[i]&0xc0)===0x80,"invalid UTF8 continuation");p=(p<<6)|(bytes[i++]&63);}need(n===0||(n===1&&p>=0x80)||(n===2&&p>=0x800)||(n===3&&p>=0x10000),"noncanonical UTF8");need(p<=0x10ffff&&!(p>=0xd800&&p<=0xdfff),"invalid Unicode scalar");piece+=String.fromCodePoint(p);if(piece.length>16384){out.push(piece);piece="";}}out.push(piece);return out.join("");}
function decode64(s){need(typeof s==="string"&&s.length%4===0&&/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(s),"canonical base64 syntax");const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",size=s.length?3*s.length/4-(s.endsWith("==")?2:s.endsWith("=")?1:0):0,out=new Uint8Array(size);let pos=0;for(let i=0;i<s.length;i+=4){const a=alphabet.indexOf(s[i]),b=alphabet.indexOf(s[i+1]),c=s[i+2]==="="?0:alphabet.indexOf(s[i+2]),d=s[i+3]==="="?0:alphabet.indexOf(s[i+3]);if(s[i+2]==="=")need((b&15)===0,"nonzero base64 pad bits");else if(s[i+3]==="=")need((c&3)===0,"nonzero base64 pad bits");const n=(a<<18)|(b<<12)|(c<<6)|d;if(pos<size)out[pos++]=(n>>>16)&255;if(pos<size)out[pos++]=(n>>>8)&255;if(pos<size)out[pos++]=n&255;}return utf8(out);}
need(typeof pin==="function"&&equal(pin(""),{git_blob:"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",bytes:0,sha256:"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"}),"verified UTF8/Git/SHA pin helper required");

function parseReports(raw,provenance,family,selectedPaths=null){
 need(selectedPaths===null||(Array.isArray(selectedPaths)&&selectedPaths.every(safePath)&&new Set(selectedPaths).size===selectedPaths.length),"explicit unique selected original paths");
 const requested=selectedPaths===null?null:new Set(selectedPaths),deferred=[];
 need(typeof raw==="string"&&obj(provenance)&&validPin(provenance.log_pin),"original log text and pin required");
 exactPin(raw,provenance.log_pin,"original workflow log");
 need(integer(provenance.run_id)&&provenance.run_id>0&&integer(provenance.job_id)&&provenance.job_id>0&&/^[0-9a-f]{40}$/.test(provenance.head_sha||""),"actual run/job/head metadata");
 need(family==="generation"||family==="solver","report family");
 const prefix=family==="generation"?"ROOT197_FACTOR32_PREP_TEXT_":"ROOT197_FACTOR32_SOLVER_TEXT_";
 const allowedPrefixes=family==="generation"?["p196-factor32-generated01/","p196-factor32-prepare-control01/"]:
  ["p196-factor32-cadical-control01/","p196-factor32-native-cadical/","p196-factor32-input-artifact/","p196-factor32-cadical-runtime01/evidence/"];
 function scopedPath(path){return safePath(path)&&allowedPrefixes.some(p=>path.startsWith(p));}
 const rows=new Map(),problems=[],statusRecords=[],statusPaths=new Set();
 let summary=null,statusSummary=null,summaryLine=null,statusSummaryLine=null,recognized=0;
 function problem(line,message,path=null){problems.push({line,path,message});}
 function row(path,line){need(scopedPath(path),"unsafe or wrong-scope report path");if(!rows.has(path))rows.set(path,{path,meta:null,chunks:new Map(),done:null,bad:false,lines:[]});const r=rows.get(path);r.lines.push(line);return r;}
 function parseObject(text,label){const v=JSON.parse(text);need(obj(v),label+" JSON object");return v;}
 const lines=raw.split(/\r?\n/);
 for(let li=0;li<lines.length;li++){
  const number=li+1,line=lines[li].replace(/^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d(?:\.\d+)?Z /,"");
  let path=null;
  try{
   if(line.startsWith(prefix+"META ")){
    recognized++;need(summary===null,"META after closing report");const m=parseObject(line.slice((prefix+"META ").length),"META");path=m.path;const r=row(path,number);
    need(r.meta===null,"duplicate file META");need(validPin(m.pin)&&integer(m.chunks)&&m.chunks>=0,"META pin/count");
    const maximum=family==="generation"?134217728:8388608;
    need(m.pin.bytes<=maximum,"META exceeds selected exporter byte ceiling");
    const chars=4*Math.ceil(m.pin.bytes/3);need(m.chunks===Math.ceil(chars/6000),"META exact chunk count");
    if(family==="generation")need(m.empty===(m.pin.bytes===0),"generation empty-file flag");
    r.meta=m;
   }else if(line.startsWith(prefix+"CHUNK ")){
    recognized++;let c;
    if(family==="generation"){
     const m=/^(\S+) (0|[1-9][0-9]*) ([A-Za-z0-9+/]+={0,2})$/.exec(line.slice((prefix+"CHUNK ").length));
     need(m!==null,"generation plain path/index/base64 CHUNK");c={path:m[1],index:Number(m[2]),base64:m[3]};
    }else c=parseObject(line.slice((prefix+"CHUNK ").length),"CHUNK");
    path=c.path;const r=row(path,number);need(r.meta!==null&&r.done===null&&summary===null,"CHUNK outside original file framing");
    need(integer(c.index)&&c.index>=0&&c.index<r.meta.chunks&&!r.chunks.has(c.index),"unique in-range chunk index");
    need(typeof c.base64==="string"&&c.base64.length>0&&c.base64.length<=6000&&/^[A-Za-z0-9+/]+={0,2}$/.test(c.base64),"chunk alphabet/size");
    need(c.index===r.chunks.size,"original sequential chunk ordering");r.chunks.set(c.index,c.base64);
   }else if(line.startsWith(prefix+"DONE ")){
    recognized++;const done=parseObject(line.slice((prefix+"DONE ").length),"DONE");
    if(family==="generation"){need(summary===null,"duplicate aggregate generation DONE");summary=done;summaryLine=number;}
    else {path=done.path;const r=row(path,number);need(summary===null&&r.meta!==null&&r.done===null,"one file DONE after META, before SUMMARY");need(equal(done.pin,r.meta.pin)&&done.chunks===r.meta.chunks&&r.chunks.size===r.meta.chunks,"DONE/META exact identity and complete preceding chunks");r.done=done;}
   }else if(family==="solver"&&line.startsWith(prefix+"SUMMARY ")){
    recognized++;need(summary===null,"duplicate solver text SUMMARY");summary=parseObject(line.slice((prefix+"SUMMARY ").length),"text SUMMARY");summaryLine=number;
   }else if(family==="solver"&&line.startsWith("ROOT197_FACTOR32_STATUS ")){
    recognized++;const x=parseObject(line.slice("ROOT197_FACTOR32_STATUS ".length),"status preview");
    need(statusSummary===null&&summary===null&&scopedPath(x.path)&&validPin(x.pin)&&own(x,"value")&&!statusPaths.has(x.path),"unique bounded status preview before closing summaries");
    need(x.pin.bytes<=1048576,"status ceiling");statusPaths.add(x.path);statusRecords.push({path:x.path,pin:x.pin,value:x.value,line:number,original_file_bytes_reconstructed:false});
   }else if(family==="solver"&&line.startsWith("ROOT197_FACTOR32_STATUS_SUMMARY ")){
    recognized++;need(statusSummary===null,"duplicate bounded-status SUMMARY");statusSummary=parseObject(line.slice("ROOT197_FACTOR32_STATUS_SUMMARY ".length),"status SUMMARY");statusSummaryLine=number;
   }
  }catch(e){if(path!==null&&rows.has(path))rows.get(path).bad=true;problem(number,e.message,path);}
 }
 if(summary===null)problem(null,"missing original closing text report");
 if(family==="solver"&&statusSummary===null)problem(null,"missing original bounded-status summary");
 const files=[];
 for(const r of rows.values()){
  try{
   need(!r.bad&&r.meta!==null,"invalid file framing");need(r.chunks.size===r.meta.chunks,"missing original file chunks");
   if(family==="solver")need(r.done!==null,"missing original per-file DONE");
   const pieces=[];for(let i=0;i<r.meta.chunks;i++){const x=r.chunks.get(i);need(typeof x==="string","missing chunk "+i);if(i+1<r.meta.chunks)need(x.length===6000,"nonfinal chunk length");pieces.push(x);}
   const characterCount=pieces.reduce((n,x)=>n+x.length,0);need(characterCount===4*Math.ceil(r.meta.pin.bytes/3),"whole base64 character count");
   if(requested!==null&&!requested.has(r.path)){deferred.push({path:r.path,pin:r.meta.pin,complete_chunk_framing:true,original_byte_hash_verified:false,original_bytes_reconstructed:false});continue;}
   const encoded=pieces.join("");
   const text=decode64(encoded);exactPin(text,r.meta.pin,"decoded original "+r.path);
   files.push({path:r.path,pin:r.meta.pin,text,empty:r.meta.pin.bytes===0,complete_original_bytes:true});
  }catch(e){problem(r.lines.at(-1)||null,e.message,r.path);}
 }
 const byPath=new Map(files.map(x=>[x.path,x])),framed=new Map([...files,...deferred].map(x=>[x.path,x]));
 if(requested!==null)for(const path of requested)if(!byPath.has(path))problem(null,"requested original file is not completely recovered",path);
 if(summary!==null){
  try{
   need(Array.isArray(summary.missing)&&Array.isArray(summary.errors),"original missing/error arrays");
   need(summary.errors.length===0,"original exporter reported errors; verified files remain individually preserved");
   if(family==="generation"){
    need(summary.schema==="p196.local-factor.text-export.v1"&&Array.isArray(summary.exported),"generation aggregate DONE");
    const seen=new Set();for(const x of summary.exported){need(scopedPath(x.path)&&validPin(x.pin)&&!seen.has(x.path),"unique aggregate file identity");seen.add(x.path);need(framed.has(x.path)&&equal(framed.get(x.path).pin,x.pin),"aggregate declared original file lacks complete framing: "+x.path);}
    need(summary.CNF_printed===false&&summary.runtime_binaries_printed===false&&summary.no_text_truncation===true&&summary.empty_streams_preserved_by_exact_zero_byte_pin===true,"generation original export policy");
    need(summary.full_ENCODING_exported===summary.exported.some(x=>x.path.endsWith("/outputs/data/ENCODING.json")),"exact original ENCODING export flag");
    for(const x of [...files,...deferred])need(seen.has(x.path),"file absent from aggregate successful export");
   }else{
    need(Array.isArray(summary.artifact_only)&&summary.partial_file_truncation===false&&summary.original_artifact_upload_precedes_all_reports===true,"solver text summary policy");
    need(summary.solver_stdout_model_CNF_encoding_candidate_Lean_are_artifact_only===true,"original model/CNF/encoding remain artifact-only");
   }
  }catch(e){problem(summaryLine,e.message);}
 }
 if(statusSummary!==null){
  try{
   need(Array.isArray(statusSummary.missing)&&Array.isArray(statusSummary.errors)&&Array.isArray(statusSummary.artifact_only),"bounded-status arrays");
   need(statusSummary.errors.length===0,"original bounded-status exporter reported errors");
   need(typeof statusSummary.prior_artifact_upload_id==="string"&&/^(?:[1-9][0-9]*)?$/.test(statusSummary.prior_artifact_upload_id)&&statusSummary.prior_artifact_upload_reported===(statusSummary.prior_artifact_upload_id!==""),"original reported artifact identity");
   need(statusSummary.model_CNF_encoding_printed===false&&statusSummary.data_only_recovery_requires_original_artifact===true,"bounded-status original data policy");
  }catch(e){problem(statusSummaryLine,e.message);}
 }
 for(const preview of statusRecords){
  if(byPath.has(preview.path)){
   try{const x=byPath.get(preview.path);need(equal(x.pin,preview.pin),"status/text original pin differs");need(equal(read(x.text,"original status-file JSON"),preview.value),"status semantic preview differs from complete original JSON");}
   catch(e){problem(preview.line,e.message,preview.path);}
  }
 }
 return {schema:"p196.local-factor.original-text-parse.v1",family,provenance:clone(provenance),
  status:problems.length?"INCOMPLETE_OR_REJECTED_ORIGINAL_EXPORT":deferred.length?"EXACT_SELECTED_ORIGINAL_TEXT_WITH_DEFERRED_FILES":"EXACT_DECLARED_ORIGINAL_TEXT_EXPORT",
  complete:problems.length===0&&deferred.length===0,complete_requested_files:problems.length===0,
  selected_paths:selectedPaths,deferred_files:deferred,recognized_records:recognized,files,original_report:summary,
  bounded_status_previews:statusRecords,bounded_status_summary:statusSummary,status_summary_line:statusSummaryLine,
  problems,reported_missing:summary?.missing??null,reported_errors:summary?.errors??null,
  reported_artifact_only:summary?.artifact_only??null,
  semantic_previews_are_original_file_bytes:false,unavailable_artifact_data_reconstructed:false,
  complete_covers_only_declared_files:true,reported_missing_files_are_not_fabricated:true,
  workflow_success_not_inferred:true,artifact_upload_not_independently_verified_by_parser:true,
  generation_aggregate_is_a_log_record_not_original_TEXT_EXPORT_INDEX_file_bytes:true,
  empty_files_require_the_exact_zero_byte_pin:true,encoder_calls:0,solver_calls:0,Lean_calls:0};
}

function bindGenerationPreparation(T,f){
 const facts=rootFacts(f),control=read(template(T,"generation_control"),"held generation control");
 const contract=read(template(T,"contract"),"held source contract"),auth=read(template(T,"generation_authorization"),"held generation authority");
 need(f.reserved_seconds>=control.job_ceiling_seconds.sum_without_queue_gaps,"actual allowance below unchanged generation ceiling");
 need(equal(control.generated_pins,{cnf:null,encoding:null,readback:null,counts:null,artifact:null}),"original control keeps future generation outputs null");
 control.status="FROZEN_EXACT_FACTOR32_INPUT_GENERATION";
 control.preparation_parent=f.parent_commit;control.source_peer=facts.peerPin;control.budget_before=facts.budgetPin;control.reserved_seconds=f.reserved_seconds;
 const controlRaw=json(control),controlPin=pin(controlRaw),inverses=[];
 let runner=template(T,"generation_runner");
 let edit=replaceOne(runner,"CONTROL_PIN=None","CONTROL_PIN=json.loads(r'''"+JSON.stringify(controlPin)+"''')","sole generation CONTROL_PIN");runner=edit.text;inverses.push(edit.inverse);
 contract.status="QUALIFIED_INPUT_SOURCE";contract.binding.source_peer=facts.peerPin;contract.binding.parent_commit=f.parent_commit;contract.binding.input_control=controlPin;
 const contractRaw=json(contract),contractPin=pin(contractRaw),runnerPin=pin(runner);
 auth.status="GRANTED_PREPARATION_ONLY";auth.control=controlPin;auth.runner=runnerPin;auth.qualified_contract=contractPin;
 auth.source_peer=facts.peerPin;auth.budget_before=facts.budgetPin;auth.reserved_seconds=f.reserved_seconds;auth.preparation_parent=f.parent_commit;auth.grant_ref=f.grant_ref;
 auth.note="Bound only from explicit Root authority plus the actual later original ledger; no solver or Lean authority.";
 const authRaw=json(auth),authPin=pin(authRaw);
 let workflow=template(T,"generation_workflow"),prefix="expected=json.loads(r'''";
 const a=workflow.indexOf(prefix)+prefix.length,b=workflow.indexOf("''')",a),expected=read(workflow.slice(a,b),"generation expected-file map");
 need(Object.keys(expected).length===15,"original15 role map");
 for(const [role,row] of Object.entries(SPEC.static_inputs))need(equal(expected[row.name],row.pin),"fixed generation source "+role);
 Object.assign(expected,{"CONTROL01.json":controlPin,"prepare_inputs01.py":runnerPin,"QUALIFIED_CONTRACT.json":contractPin,
                         "SOURCE_PEER.json":facts.peerPin,"BUDGET_BEFORE.json":facts.budgetPin});
 edit=replaceJsonSpan(workflow,prefix,expected,"generation exact15 files");workflow=edit.text;inverses.push(edit.inverse);
 edit=replaceJsonSpan(workflow,"wanted_auth=json.loads(r'''",authPin,"generation exact fresh grant");workflow=edit.text;inverses.push(edit.inverse);
 edit=replaceOne(workflow,'"HELD_ROOT_PREPARATION_PARENT"',JSON.stringify(f.parent_commit),"generation actual parent");workflow=edit.text;inverses.push(edit.inverse);
 const files={"CONTROL01.json":controlRaw,"prepare_inputs01.py":runner,"QUALIFIED_CONTRACT.json":contractRaw,
  "ENTRY_AUTHORIZATION.json":authRaw,"SOURCE_PEER.json":f.source_peer_raw,"BUDGET_BEFORE.json":f.budget_raw,"WORKFLOW.yml":workflow};
 return {schema:"p196.local-factor.root-generation-binding.v1",status:"BOUND_REVIEWABLE_FILES_NO_ENTRY",
  ...collect(files),preparation_parent:f.parent_commit,generation_attempt_id:SPEC.generation_attempt_id,
  source_inverse:inverses,static_inputs_required:clone(SPEC.static_inputs),original_generated_fields_remain_null:true,source_contract_only_four_leaves_changed:true,
  actual_generation_result:null,commit_actions:0,ref_actions:0,encoder_calls:0,solver_calls:0,Lean_calls:0};
}
function bindGenerationActivation(T,bound,preparationCommit){
 need(bound?.schema==="p196.local-factor.root-generation-binding.v1"&&bound.status==="BOUND_REVIEWABLE_FILES_NO_ENTRY","exact prepared generation bundle");
 need(/^[0-9a-f]{40}$/.test(preparationCommit||""),"actual one-parent preparation commit required");
 for(const [name,raw]of Object.entries(bound.files))exactPin(raw,bound.pins[name],"bound generation "+name);
 const a=read(template(T,"generation_activation"),"held generation activation");
 a.status="ACTIVATE_ONCE";a.preparation_commit=preparationCommit;a.preparation_base=bound.preparation_parent;
 a.authorization_pin=bound.pins["ENTRY_AUTHORIZATION.json"];a.control_pin=bound.pins["CONTROL01.json"];
 a.runner_pin=bound.pins["prepare_inputs01.py"];a.qualified_contract_pin=bound.pins["QUALIFIED_CONTRACT.json"];a.workflow_pin=bound.pins["WORKFLOW.yml"];
 a.note="Root must independently verify actual preparation commit parent/tree; only this reviewed activation file may be added in its child.";
 return {file:"ACTIVATION.json",text:json(a),pin:pin(json(a)),commit_actions:0,ref_actions:0,native_calls:0};
}
function countShape(c){
 need(obj(c)&&Object.keys(c).sort().join(",")==="clauses,histogram,literals,variables","whole measured DIMACS counts");
 need(["variables","clauses","literals"].every(k=>integer(c[k])&&c[k]>0)&&obj(c.histogram),"actual positive DIMACS counts");
 need(Object.entries(c.histogram).every(([k,v])=>/^(0|[1-9][0-9]*)$/.test(k)&&integer(v)&&v>0),"exact measured histogram");
 need(Object.values(c.histogram).reduce((a,b)=>a+b,0)===c.clauses&&Object.entries(c.histogram).reduce((a,[k,v])=>a+Number(k)*v,0)===c.literals,"whole clause/literal histogram totals");
}

function qualifyOriginalGeneration(T,g){
 need(obj(g)&&obj(g.originals)&&typeof g.generation_intake_raw==="string","actual original generation intake/texts required");
 const required=["preparation","readback","data_custody","encoder_result","generation_result","qualified_contract","generation_control","generation_peer","generation_runtime","generation_manifest"];
 const values={},pins={};for(const k of required){values[k]=read(g.originals[k],"original "+k);pins[k]=pin(g.originals[k]);}
 const p=values.preparation,r=values.readback,e=values.encoder_result,z=values.generation_result,q=values.qualified_contract,c=values.generation_control,rt=values.generation_runtime;
 need(p.schema==="p196.local-factor.preparation.v1"&&p.status==="PREPARED_EXACT_LOCAL_FACTOR_INPUTS_NO_SOLVER"&&z.schema==="p196.local-factor.hosted-preparation-result.v1"&&z.status===p.status,"original generation success, never invented");
 need(p.generation_attempt_id===SPEC.generation_attempt_id&&z.generation_attempt_id===SPEC.generation_attempt_id&&r.attempt_id===SPEC.generation_attempt_id&&e.attempt_id===SPEC.generation_attempt_id,"same original generation attempt");
 need(z.encoder_process_calls===1&&z.validator_process_calls===1&&z.runtime_version_process_calls===1&&z.encoder_calls===1&&z.validator_calls===1&&z.solver_calls===0&&z.map_calls===0&&z.renderer_calls===0&&z.native_proof_calls===0,"actual wrapper process/call counters");
 need(p.encoder_calls===1&&p.validator_calls===1&&p.runtime_version_process_calls===1&&p.solver_calls===0&&p.map_calls===0&&p.renderer_calls===0&&p.native_proof_calls===0,"original measured generation calls");
 need(r.schema==="p196.local-factor.readback.v1"&&r.status==="EXACT_ORIGINAL_STEP_FULL_PROFILE_CNF"&&r.encoder_calls_in_readback===0&&r.solver_calls===0&&r.native_calls===0,"original independent readback");
 need(e.schema==="p196.local-factor.generation-result.v1"&&e.status==="GENERATED_AWAITING_INDEPENDENT_READBACK"&&e.encoder_calls===1&&e.solver_calls===0&&e.native_calls===0,"original encoder result");
 countShape(p.counts);need(equal(p.counts,r.counts)&&equal(p.counts,e.counts)&&equal(p.counts,z.counts),"same whole original counts");
 need(equal(p.input_files,r.files)&&equal(p.input_files,e.files)&&equal(p.input_files,z.input_files),"same whole original data pins");
 need(equal(p.readback,pins.readback)&&equal(z.readback,pins.readback)&&equal(p.original_encoder_result,pins.encoder_result)&&equal(z.preparation,pins.preparation),"exact original result/readback/preparation joins");
 need(equal(p.qualified_contract,pins.qualified_contract)&&equal(r.contract,pins.qualified_contract)&&equal(p.control,pins.generation_control)&&equal(p.source_peer,pins.generation_peer),"immutable original contract/control/peer joins");
 need(equal(p.custody,pins.data_custody)&&equal(z.custody,pins.data_custody)&&equal(p.runtime,pins.generation_runtime),"original full custody/runtime joins");
 need(equal(p.source_files,SPEC.static_inputs)&&equal(r.sourceFiles,SPEC.sources)&&equal(r.sourcePins,SPEC.suppliers),"literal original four-source closure");
 need(equal(c.inputs,SPEC.static_inputs)&&c.schema==="p196.local-factor.hosted-input-preparation.v1"&&c.status==="FROZEN_EXACT_FACTOR32_INPUT_GENERATION"&&c.generation_attempt_id===SPEC.generation_attempt_id,"actual original generation control");
 need(equal(c.source_peer,pins.generation_peer)&&equal(p.budget_before,c.budget_before)&&validPin(p.authorization)&&p.all_text_exports_required===true,"original control/peer/budget/authorization joins");
 const originalControl=read(template(T,"generation_control"),"original held generation control"),restoredControl=clone(c);
 for(const k of["status","preparation_parent","source_peer","budget_before","reserved_seconds"])restoredControl[k]=clone(originalControl[k]);
 need(equal(restoredControl,originalControl),"only five original generation-control qualification leaves");
 need(q.status==="QUALIFIED_INPUT_SOURCE"&&equal(q.sources,SPEC.sources)&&equal(q.suppliers,SPEC.suppliers)&&equal(q.scope,SPEC.scope),"unchanged original application contract");
 const templateContract=read(template(T,"contract"),"frozen source contract"),restored=clone(q);restored.status=templateContract.status;
 for(const k of["source_peer","parent_commit","input_control"])restored.binding[k]=templateContract.binding[k];
 need(equal(restored,templateContract),"original contract differs only by four qualification leaves");
 need(equal(q.binding.input_control,pins.generation_control)&&equal(q.binding.source_peer,pins.generation_peer)&&q.binding.parent_commit===c.preparation_parent,"same original qualification");
 need(equal(p.input_files.config,TEMPLATE_PINS.config)&&equal(q.configuration,TEMPLATE_PINS.config)&&r.contains_empty_clause===(p.counts.histogram["0"]>0),"original configuration/histogram");
 for(const [k,row]of Object.entries(SPEC.static_inputs))pins[k]=row.pin;
 pins.cnf=p.input_files.cnf;pins.encoding=p.input_files.encoding;
 pins.node_binary=rt.node?.pin;pins.python_binary=rt.python?.pin;
 need(Object.keys(pins).length===24&&equal(Object.keys(pins).sort(),Object.keys(INPUT_NAMES).sort())&&Object.values(pins).every(validPin),"all24 exact original roles");
 need(rt.schema==="p196.local-factor.runtime-custody.v1"&&rt.binary_copies_full_readback===true&&rt.runtime_downloads===0&&rt.provider_downloads===0&&rt.provider_calls===0,"original generation runtime custody");
 need(values.data_custody.schema==="p196.local-factor.data-custody.v1"&&values.data_custody.status==="EXACT_ORIGINAL_ARTIFACT_BYTES_NOT_CREATED_AS_ORDINARY_GIT_BLOBS"&&values.data_custody.ordinary_git_creation===false&&values.data_custody.logical_git_ids_must_not_be_fetched_as_existing_blobs===true&&values.data_custody.whole_cnf_readback===true&&values.data_custody.whole_encoding_readback===true,"original data custody policy");
 need(values.generation_manifest.schema==="p196.local-factor.original-output-manifest.v1"&&values.generation_manifest.status==="COMPLETE_ORIGINAL_FILES"&&Array.isArray(values.generation_manifest.files)&&values.generation_manifest.solver_calls===0&&values.generation_manifest.native_proof_calls===0,"original complete output-manifest identity");

 const config=read(template(T,"config"),"original frozen configuration");
 need(equal(p.configuration,config),"whole original configuration object");
 const metadata=read(g.artifact_metadata_raw,"original artifact API metadata");
 need(integer(g.run_id)&&g.run_id>0&&integer(g.artifact_id)&&g.artifact_id>0&&/^[0-9a-f]{40}$/.test(g.head_sha||""),"actual generation run/head/artifact");
 need(metadata.id===g.artifact_id&&metadata.name==="root197-factor32-inputs-"+g.run_id+"-attempt-1"&&metadata.expired===false&&metadata.workflow_run.id===g.run_id&&metadata.workflow_run.head_sha===g.head_sha,"same original artifact identity");
 need(obj(g.archive_pin)&&Object.keys(g.archive_pin).sort().join(",")==="bytes,sha256"&&integer(g.archive_pin.bytes)&&g.archive_pin.bytes>0&&/^[0-9a-f]{64}$/.test(g.archive_pin.sha256)&&metadata.size_in_bytes===g.archive_pin.bytes&&metadata.digest==="sha256:"+g.archive_pin.sha256,"exact archive metadata pin");
 need(obj(g.exact_members)&&equal(Object.keys(g.exact_members).sort(),Object.values(INPUT_NAMES).sort()),"actual exact24-member map, not path hints");
 const selected=new Set();for(const [role,name]of Object.entries(INPUT_NAMES)){const m=g.exact_members[name];need(obj(m)&&safePath(m.member)&&!selected.has(m.member)&&equal(m.pin,pins[role]),"actual unique member for "+role);selected.add(m.member);}
 const artifact=clone(read(template(T,"solver_descriptor"),"held solver descriptor").input_artifact);
 artifact.status="QUALIFIED_EXACT_FACTOR32_GENERATION_ARTIFACT";artifact.artifact_id=g.artifact_id;artifact.artifact_name=metadata.name;artifact.run_id=g.run_id;artifact.head_sha=g.head_sha;artifact.archive_pin=clone(g.archive_pin);artifact.exact_members=clone(g.exact_members);
 need(g.archive_pin.bytes<=artifact.maximum_archive_bytes,"source archive size ceiling");
 return {schema:"p196.local-factor.original-generation-binding.v1",status:"EXACT_ORIGINAL_GENERATION_METADATA_BOUND",
  input_pins:pins,counts:clone(p.counts),input_artifact:artifact,generation_intake:pin(g.generation_intake_raw),
  original_qualified_contract_raw:g.originals.qualified_contract,original_readback_raw:g.originals.readback,
  original_preparation_raw:g.originals.preparation,artifact_metadata_pin:pin(g.artifact_metadata_raw),
  artifact_bytes_not_downloaded_by_helper:true,original_texts_not_rewritten:true,encoder_calls:0,solver_calls:0,Lean_calls:0};
}

function resourceChoice(f,remaining){
 need(obj(f.process_limits)&&equal(Object.keys(f.process_limits).sort(),["decode","maps","render","solver"]),"explicit four process ceilings required");
 for(const [name,l]of Object.entries(f.process_limits)){
  need(obj(l)&&equal(Object.keys(l).sort(),["as_bytes","cpu_seconds","cpus","wall_seconds"]),"exact "+name+" resource fields");
  need(l.cpus===1&&l.as_bytes===8589934592&&integer(l.cpu_seconds)&&integer(l.wall_seconds)&&l.cpu_seconds>0&&l.wall_seconds>=l.cpu_seconds,"held "+name+" CPU/wall choice");
 }
 const c=f.workflow_ceiling;
 need(obj(c)&&equal(Object.keys(c).sort(),["cleanup_minutes","main_minutes","positive_native_reserve_seconds","solver_step_minutes","sum_without_queue_gaps","timestamp_seconds"]),"explicit workflow ceiling fields");
 need(Object.values(c).every(x=>integer(x)&&x>0)&&c.cleanup_minutes===10&&c.timestamp_seconds===1&&c.main_minutes>c.solver_step_minutes,"held main/solver-step/cleanup ceilings");
 need(c.sum_without_queue_gaps===60*(c.main_minutes+10)+1&&c.positive_native_reserve_seconds>=3780&&c.sum_without_queue_gaps+c.positive_native_reserve_seconds<=remaining,"preserve final positive gate plus Root's actual pending proof allowance");
 need(60*c.solver_step_minutes>=Object.values(f.process_limits).reduce((sum,l)=>sum+l.wall_seconds+10,0)+60,"all positive-stage walls/reap/metadata headroom");
 return {limits:clone(f.process_limits),ceiling:clone(c)};
}
function bindSolverPreparation(T,f,g){
 const facts=rootFacts(f),data=qualifyOriginalGeneration(T,g),resources=resourceChoice(f,f.reserved_seconds);
 const d=read(template(T,"solver_descriptor"),"held solver descriptor");
 const a=read(template(T,"solver_authorization"),"held solver authorization");
 const reservation=read(template(T,"solver_reservation"),"held original reservation");
 const runner=template(T,"solver_runner"),transport=template(T,"solver_transport"),bootstrap=template(T,"solver_bootstrap");
 need(equal(d.fixed,SPEC)&&equal(d.input_names,INPUT_NAMES),"selected u0/r32 Factor32 application stays fixed");
 reservation.status="RESERVED_FOR_ONE_ORIGINAL_ATTEMPT";reservation.parent_checkpoint=f.parent_commit;reservation.budget_before=facts.budgetPin;
 reservation.total_reserved_seconds=f.reserved_seconds;reservation.workflow_ceiling=resources.ceiling;
 const reservationRaw=json(reservation),reservationPin=pin(reservationRaw);
 d.status="QUALIFIED_EXACT_FACTOR32_SINGLE_SOLVER";d.input_pins=data.input_pins;d.counts=data.counts;d.input_artifact=data.input_artifact;
 d.process_limits=resources.limits;d.preparation_parent=f.parent_commit;d.budget_before=facts.budgetPin;d.reservation=reservationPin;
 d.reserved_seconds=f.reserved_seconds;d.workflow_ceiling=resources.ceiling;d.source_peer=facts.peerPin;d.generation_intake=data.generation_intake;
 d.entry_requirements.actual_grant={owner:"/root",grant_ref:f.grant_ref,attempt_id:SPEC.attempt_id,maximum_solver_calls:1,maximum_encoder_calls:0,maximum_native_proof_calls:0};
 const descriptorRaw=json(d),descriptorPin=pin(descriptorRaw);
 a.status="AUTHORIZED_SINGLE_FACTOR32_ATTEMPT";a.grant_ref=f.grant_ref;a.descriptor_pin=descriptorPin;
 for(const k of["input_artifact","input_pins","counts","process_limits","preparation_parent","budget_before","reservation","reserved_seconds","workflow_ceiling","source_peer","generation_intake"])a[k]=clone(d[k]);
 need(equal(a.runner_pin,pin(runner))&&equal(a.input_transport,pin(transport))&&equal(a.runtime_bootstrap,pin(bootstrap))&&equal(a.call_limits,SPEC.calls),"exact selected source/call closure");
 const authRaw=json(a),authPin=pin(authRaw),inverses=[];
 let workflow=template(T,"solver_workflow"),prefix="expected = json.loads(r'''";
 const at=workflow.indexOf(prefix)+prefix.length,to=workflow.indexOf("''')",at),expected=read(workflow.slice(at,to),"solver exact-file map");
 need(Object.keys(expected).length===8,"original eight workflow file roles");
 need(equal(expected["factor_cadical.py"],pin(runner))&&equal(expected["transport_inputs.py"],pin(transport))&&equal(expected["runtime_bootstrap.py"],pin(bootstrap)),"static selected executables");
 Object.assign(expected,{"DESCRIPTOR.json":descriptorPin,"BUDGET_BEFORE.json":facts.budgetPin,"RESERVATION.json":reservationPin,
                         "SOLVER_SOURCE_PEER.json":facts.peerPin,"GENERATION_INTAKE.json":data.generation_intake});
 let edit=replaceJsonSpan(workflow,prefix,expected,"solver exact eight-file map");workflow=edit.text;inverses.push(edit.inverse);
 edit=replaceOne(workflow,"          authorization_pin = None\n","          authorization_pin = json.loads(r'''"+JSON.stringify(authPin)+"''')\n","fresh solver grant");workflow=edit.text;inverses.push(edit.inverse);
 edit=replaceOne(workflow,"          preparation_base = None\n","          preparation_base = "+JSON.stringify(f.parent_commit)+"\n","actual solver parent");workflow=edit.text;inverses.push(edit.inverse);
 edit=replaceJsonSpan(workflow,"workflow_ceiling = json.loads(r'''",resources.ceiling,"exact resource mirror");workflow=edit.text;inverses.push(edit.inverse);
 edit=replaceOne(workflow,"\n    timeout-minutes: null\n","\n    timeout-minutes: "+resources.ceiling.main_minutes+"\n","actual main ceiling");workflow=edit.text;inverses.push(edit.inverse);
 edit=replaceOne(workflow,"\n        timeout-minutes: null\n","\n        timeout-minutes: "+resources.ceiling.solver_step_minutes+"\n","actual solver-step ceiling");workflow=edit.text;inverses.push(edit.inverse);
 const files={"factor_cadical.py":runner,"transport_inputs.py":transport,"runtime_bootstrap.py":bootstrap,
  "DESCRIPTOR.json":descriptorRaw,"RESERVATION.json":reservationRaw,"ENTRY_AUTHORIZATION.json":authRaw,
  "BUDGET_BEFORE.json":f.budget_raw,"SOLVER_SOURCE_PEER.json":f.source_peer_raw,
  "GENERATION_INTAKE.json":g.generation_intake_raw,"WORKFLOW.yml":workflow};
 return {schema:"p196.local-factor.root-solver-binding.v1",status:"BOUND_REVIEWABLE_FILES_NO_ENTRY",
  ...collect(files),preparation_parent:f.parent_commit,input_artifact:data.input_artifact,input_pins:data.input_pins,
  original_generation_contract:data.original_qualified_contract_raw,original_generation_readback:data.original_readback_raw,
  original_generation_preparation:data.original_preparation_raw,source_inverse:inverses,
  original_generation_bytes_unchanged:true,actual_generation_metadata:data,
  commit_actions:0,ref_actions:0,encoder_calls:0,solver_calls:0,Lean_calls:0};
}
function bindSolverActivation(T,bound,preparationCommit){
 need(bound?.schema==="p196.local-factor.root-solver-binding.v1"&&bound.status==="BOUND_REVIEWABLE_FILES_NO_ENTRY","exact prepared solver bundle");
 need(/^[0-9a-f]{40}$/.test(preparationCommit||""),"actual one-parent solver preparation commit");
 for(const [name,raw]of Object.entries(bound.files))exactPin(raw,bound.pins[name],"bound solver "+name);
 const a=read(template(T,"solver_activation"),"held solver activation");
 a.status="ACTIVATE_ONCE";a.preparation_commit=preparationCommit;a.preparation_base=bound.preparation_parent;
 a.authorization_pin=bound.pins["ENTRY_AUTHORIZATION.json"];a.descriptor_pin=bound.pins["DESCRIPTOR.json"];
 a.runner_pin=bound.pins["factor_cadical.py"];a.input_transport_pin=bound.pins["transport_inputs.py"];
 a.runtime_bootstrap_pin=bound.pins["runtime_bootstrap.py"];a.input_artifact=clone(bound.input_artifact);a.workflow_pin=bound.pins["WORKFLOW.yml"];
 return {file:"ACTIVATION.json",text:json(a),pin:pin(json(a)),commit_actions:0,ref_actions:0,native_calls:0};
}

function heldInventory(T){
 const result={template_pins:clone(TEMPLATE_PINS),null_fields:{},literal_placeholders:{},
  static_generation_limits_are_unchanged_source_constants:true,actual_solver_resources:null,
  generation_input_artifact:null,actual_generation_counts:null,actual_root_parent:null,actual_original_ledger:null};
 function visit(v,path,out){if(v===null){out.push(path);return;}if(Array.isArray(v)){v.forEach((x,i)=>visit(x,path+"["+i+"]",out));return;}if(obj(v))for(const [k,x]of Object.entries(v))visit(x,path?path+"."+k:k,out);}
 for(const key of["generation_control","generation_authorization","generation_activation","contract",
                  "solver_descriptor","solver_reservation","solver_authorization","solver_activation"]){
  const out=[];visit(read(template(T,key),key),"",out);result.null_fields[key]=out;
 }
 result.literal_placeholders={
  generation_runner:["CONTROL_PIN=None"],
  generation_workflow:["expected: five null file pins","wanted_auth: null","HELD_ROOT_PREPARATION_PARENT"],
  solver_workflow:["expected: five null file pins","authorization_pin = None","preparation_base = None",
                   "workflow_ceiling: four null resource leaves","main timeout-minutes: null","solver-step timeout-minutes: null"]};
 result.intentionally_null_fields=[
  "generation_control.generated_pins.*: remain null forever in the immutable input control",
  "generation_control.current_authority: remain null; later authorization binds the control without a reverse hash",
  "contract.generated_input.* 和 contract.root_authority.*: remain unchanged in the original qualified contract",
  "contract.positive_return_schema nullable pins: remain unchanged; actual SAT metadata is a separate original file",
  "contract.scope.head_filter 和 lap_distinctness_filter: remain null",
  "solver_descriptor.fixed.scope.head_filter and lap_distinctness_filter: remain null as the selected free filters"];
 result.historical_source_counters="Original contract.current_execution counters stay unchanged; measured calls come from actual PREPARATION/results/terminals.";
 result.original_input_roles=clone(INPUT_NAMES);
 return result;
}
return {templatePins:clone(TEMPLATE_PINS),heldInventory,parseReports,
 bindGenerationPreparation,bindGenerationActivation,qualifyOriginalGeneration,
 bindSolverPreparation,bindSolverActivation,
 executionPolicy:"Pure source/metadata/text functions only. No filesystem, network, Git, encoder, decoder, original map, renderer, solver, Lean, commit or ref action."};
}
