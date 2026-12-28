async function publishCheckedQ1Component(n,parent){
const H=new Function(load("root_departure_zero54_hash_helpers")+"\n"+load("root_compact_projection_codec_v1")+"\nreturn {fingerprint,sha256bytes,compactBase64Decode};")();
const v=load("root_q1_"+n+"_transfer"),bs=load("root_q1_"+n+"_gzip_base64"),bin=H.compactBase64Decode(bs,1000000);
if(bin.length!==v.gzip.bytes||H.sha256bytes(bin)!==v.gzip.sha256)throw Error("binary fingerprint "+n);
const b={...v.bundle,[v.gzip.file]:{encoding:"base64",base64:bs,bytes:v.gzip.bytes,sha256:v.gzip.sha256,git_blob_sha1:v.gzip.git_blob_sha1,mode:"100644"}};
store("root_q1_"+n+"_bundle",b);
const a={key:"root_q1_"+n,root:"research/checkpoints/f86-middle-eleven-twelve-ten-seventeen-one-nine-nine-"+n+"-20261225",parent:parent.commit,base_tree:parent.tree,message:"Prove checked Q23-one nine-nine "+n+" with exact Lean replay and preserved failures"};
const p=await new Function("tools","load","store",load("root_publish_original_projection_helper")+"\nreturn publishBoundOriginalBundle(arguments[3],arguments[4]);")(tools,load,store,a,b);
await new Function("tools","load","store",load("root_verify_original_projection_helper")+"\nreturn verifyOriginalPublication(arguments[3],arguments[4],arguments[5],arguments[6],arguments[7]);")(tools,load,store,p,b,Object.fromEntries(Object.keys(b).map(k=>[k,"added"])),null,"root_q1_"+n+"_readback");
const text=JSON.stringify(load("root_q1_"+n+"_readback"),null,2)+"\n",receipt={"PUBLICATION_READBACK.json":{text,...H.fingerprint(text)}};
store("root_q1_"+n+"_receipt_bundle",receipt);
const rp=await new Function("tools","load","store",load("root_publish_cloud_text_bundle_helper")+"\nreturn publishBoundTextBundle(arguments[3],arguments[4]);")(tools,load,store,{key:"root_q1_"+n+"_receipt",root:a.root+"-readback",parent:p.commit,base_tree:p.tree,message:"Record exact whole "+n+" proof/object publication readback"},receipt);
await new Function("tools","load","store",load("root_verify_cloud_text_publication_helper")+"\nreturn verifyTextPublication(arguments[3],arguments[4],arguments[5],arguments[6],arguments[7]);")(tools,load,store,rp,receipt,{"PUBLICATION_READBACK.json":"added"},null,"root_q1_"+n+"_receipt_readback");
store("root_q1_latest_checked_component_publication",rp);
return {component:n,publication:p,readback:rp,whole_files:Object.keys(b).length,status:"PASS"};
}