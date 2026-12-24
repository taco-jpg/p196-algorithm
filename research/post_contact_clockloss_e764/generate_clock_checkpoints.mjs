#!/usr/bin/env node
/** Exact finite certificate encoding after full-reach kernel reduction exceeded memory.
 * Only the same eight source tuples are generated; every seed binding and block
 * must still be verified in Lean. Source recipe f05546d25fdfb3bf308dd8ca25a57e1114ae7762.
 */
import fs from "node:fs";
import path from "node:path";
import {createHash} from "node:crypto";
import {fileURLToPath} from "node:url";
function generateClockCheckpoints(dataSource, blockSize=4) {
  const table = name => {
    const p=dataSource.indexOf("def "+name+" ");
    if(p<0)throw new Error("Missing table "+name);
    const a=dataSource.indexOf("[",dataSource.indexOf(":=",p));let depth=0;
    for(let b=a;b<dataSource.length;b++){if(dataSource[b]==="[")depth++;if(dataSource[b]==="]")depth--;if(depth===0)return JSON.parse(dataSource.slice(a,b+1));}
    throw new Error("Unterminated table");
  };
  const ROOTS=table("rootHeads"), OUTERS=table("outerBands"), INNERS=table("innerBands");
  const B=t=>ROOTS[t%8],U=t=>OUTERS[t%8],V=t=>INNERS[t%6],rev=A=>A.slice().reverse();
  const C=t=>Array.from({length:(2+Math.floor((t+1)/2))%6},(_,j)=>V(t)[j%3]);
  const repeat=(A,n)=>Array.from({length:n},()=>A).flat();
  const dual=A=>rev(A).map(x=>18-x),buffer=t=>dual(V(t));
  const add=(A,Z)=>A.slice(0,Math.min(A.length,Z.length)).map((a,i)=>a+Z[i]);
  const norm=(A,c)=>{const d=[];for(const x of A){d.push((x+c)%10);c=Math.floor((x+c)/10);}return[d,c];};
  const cu=t=>norm(U(t),norm(B(t),0)[1])[1];
  const odd=(t,P,d)=>add(norm(P,cu(t))[0],rev(norm(rev(P),d)[0]));
  const left=(t,P,w)=>{const[lo,lc]=norm(P,cu(t));const[hi,hc]=norm(rev(P),Math.floor(w/10));return add([...lo,(w+lc)%10],[norm(rev(U(t)),hc)[0][0],...rev(hi)]);};
  const middle=(t,P)=>left(t,P,buffer(t)[0]);
  const advance=(t,P)=>odd(t+1,middle(t,P),1);
  const returned=(t,P)=>odd(t+1,[...middle(t,P),...buffer(t+1)],1);
  const post=P=>advance(2,returned(0,[...P,14,14]));
  const right=[1,0,1,0,0,0];
  const nextCap=(t,R)=>{const[h,d]=norm(rev(R),right[t%6]);const[l]=norm(R,1-d);return add(l,t%2?rev(h):[9*(1-d),...rev(h)]);};
  let R=[8,12,9,2,9,10];for(const t of[2,3])R=nextCap(t,R);
  if(JSON.stringify(R)!=="[17,3,6,5,5,1]")throw new Error("Initial cap mismatch");
  const files={}, cases=[], tuples=[[0,1,0],[9,1,2],[0,2,0],[9,3,2]];
  const list=A=>"["+A.join(",")+"]";
  for(let c=0;c<2;c++)for(let i=0;i<4;i++){
    const[n,a,k]=tuples[i], suffix=c===0?[16,4,7]:[7];
    const P=[...post([...U(0),...suffix]),...buffer(4)];
    const J=[...P,...dual(R),...Array(n+3).fill(9),...R];
    const raw=[...B(4),...repeat(U(4),a),...J,...repeat(V(4),k),...C(4),...repeat(rev(V(4)),k),...rev(J),...repeat(rev(U(4)),a),...rev(B(4))];
    let[D,g]=norm(raw,0);if(g!==1)throw new Error("Seed carry mismatch");D=[...D,1];
    const T=88*a+79+(c===0?275:293), prefix=c===0?[8,9,0]:[8,8], key=""+c+i;
    const snapshots=[{time:0,digits:D}];
    for(let t=1;t<=T;t++){
      const r=norm(add(D,rev(D)),0);if(r[1]>1)throw new Error("Carry out of range");
      D=r[1]===0?r[0]:[...r[0],1];
      if(!D.length||D[D.length-1]===0)throw new Error("Noncanonical literal");
      if(t%blockSize===0||t===T)snapshots.push({time:t,digits:D});
    }
    const finalPrefix=add(D,rev(D)).slice(0,prefix.length);
    if(JSON.stringify(finalPrefix)!==JSON.stringify(prefix))throw new Error("Target prefix mismatch "+key);
    let text="import P196.V3ProtectedFront.OriginalClockBlocks\n\n"+
      "/-! Bounded exact digit checkpoints for one original source. Generated from\n"+
      "the pinned source recipe; every literal block and the initial seed binding\n"+
      "must be checked by the Lean kernel. No saved state is an assumption. -/\n"+
      "namespace V3ProtectedFront.OriginalClockReach.Check"+key+"\n"+
      "open Agent120.Neutral\nopen V3ProtectedFront.OriginalClockReach\n"+
      "set_option autoImplicit false\nset_option Elab.async false\n"+
      "set_option maxRecDepth 100000\nset_option maxHeartbeats 40000000\n\n"+
      "private def d0 : List Nat := "+list(snapshots[0].digits)+"\n\n"+
      "private theorem initial : seedDigits "+c+" "+i+"=d0 := by decide +kernel\n"+
      "private theorem reach0 : digitRun (seedDigits "+c+" "+i+") 0=d0 := initial\n\n";
    for(let j=1;j<snapshots.length;j++){
      const prev=snapshots[j-1].time, cur=snapshots[j].time, width=cur-prev;
      text+="private def d"+cur+" : List Nat := "+list(snapshots[j].digits)+"\n\n"+
        "private theorem block"+cur+" : digitRun d"+prev+" "+width+"=d"+cur+" := by decide +kernel\n"+
        "private theorem reach"+cur+" : digitRun (seedDigits "+c+" "+i+") "+cur+"=d"+cur+" := by\n"+
        "  calc\n"+
        "    digitRun (seedDigits "+c+" "+i+") "+cur+" =\n"+
        "        digitRun (digitRun (seedDigits "+c+" "+i+") "+prev+") "+width+" :=\n"+
        "      digitRun_add _ "+prev+" "+width+"\n"+
        "    _ = digitRun d"+prev+" "+width+" := congrArg (fun D => digitRun D "+width+") reach"+prev+"\n"+
        "    _ = d"+cur+" := block"+cur+"\n\n";
    }
    text+="theorem checked :\n"+
      "    (pairs (reachedDigits "+c+" "+i+")).take "+prefix.length+"="+list(prefix)+" := by\n"+
      "  change (pairs (digitRun (seedDigits "+c+" "+i+") "+T+")).take "+prefix.length+"="+list(prefix)+"\n"+
      "  rw [reach"+T+"]\n  decide +kernel\n\n"+
      "#print axioms checked\nend V3ProtectedFront.OriginalClockReach.Check"+key+"\n";
    files["OriginalClockCheck"+key+".lean"]=text;
    cases.push({suffix:c,index:i,neutral:n,outer:a,inner:k,ordinary_time:T,prefix,block_count:snapshots.length-1,max_block_steps:blockSize,initial_digit_length:snapshots[0].digits.length,final_digit_length:D.length,initial_prefix:snapshots[0].digits.slice(0,10),final_pair_prefix:add(D,rev(D)).slice(0,12)});
  }
  return{files,cases,block_size:blockSize,source_pin:"0173c70e36ebb6e7c4452254082b01d567ef850d",background_blob:"c887783d9b123447551d98269b24513e74f18bb8",source_recipe_blob:"f05546d25fdfb3bf308dd8ca25a57e1114ae7762",initial_cap:R};
}
const argv=process.argv.slice(2);
const option=name=>{const i=argv.indexOf(name);return i<0?undefined:argv[i+1];};
const repo=path.resolve(path.dirname(fileURLToPath(import.meta.url)),"../..");
const input=option("--data")??path.join(repo,"lean/P196/N76AssemblyMod11/Data.lean");
const output=option("--out")??path.join(repo,"research/post_contact_clockloss_e764/generated");
const source=fs.readFileSync(input,"utf8");
const sha=s=>createHash("sha256").update(s).digest("hex");
if(sha(source)!=="29400393b6a90517f252774ceb299fe3d5ef3fbfff2627df86bcd4585761de09")
  throw new Error("Pinned background source hash mismatch");
const result=generateClockCheckpoints(source,4);
fs.mkdirSync(output,{recursive:true});
const manifests={};
for(const [name,text] of Object.entries(result.files)){
  fs.writeFileSync(path.join(output,name),text);
  manifests[name]={bytes:Buffer.byteLength(text),sha256:sha(text)};
}
const receipt={status:"UNCOMPILED_KERNEL_CERTIFICATE_ENCODING",source_pin:result.source_pin,
  background_blob:result.background_blob,source_recipe_blob:result.source_recipe_blob,
  block_size:result.block_size,cases:result.cases,files:manifests,
  seed_binding:"Every literal initial state is checked against seedDigits in Lean.",
  saved_state_premise:false,earliest_claim:false,new_source_search:false};
fs.writeFileSync(path.join(output,"CHECKPOINT_ENCODING.json"),JSON.stringify(receipt,null,2)+"\n");
process.stdout.write(JSON.stringify({output,cases:result.cases.length,blocks:result.cases.reduce((n,c)=>n+c.block_count,0),files:manifests},null,2)+"\n");
