function neutralBoundaryUnitGainAnalysis() {
"use strict";
const OLD_SHA="4d2c9fa9524c43db00e2c857624dba4a4c375ea0ffd6011b795b5fe8c56abcca";
const UNIT_MANIFEST_SHA="3e2305cea46321e3bb16de21b22023bc17fb9a8104466151d226c6485c0c4d08";
const STRICT_SOURCE="21089d79653c102bbf22ed6035dfb16a99fc2c04672a5f3d1e29292fa085d1b4";
const GAIN_SOURCE="c8190250cc2f8a7fcdeaf1b4119dd50fc8f0a9103600544a2176fa39fbdf35e0";
const STRICT_OBJECT="18c724895217b691c594cc2ca1bb04976f078c5bdd84f9176c026dfa64eec045";
const GAIN_OBJECT="23102fa5dc38742cbd368d723bd6dcbfac15199dfac7213ff828a8220b67bcb7";
function must(b,s){if(!b)throw new Error(s);}
function stricter(t,s){
 return t%2!==0 || (s.carry===0&&s.defect>=4&&s.defect<=7) ||
  (s.carry===1&&s.defect>=11&&s.defect<=14);
}
/* Reuse the losslessly saved original exact228 supports. Every new closed
walk was already an old closed walk, so no previously unsupported edge is
needed. No original graph search is restarted or reconstructed here. */
function refine(oldText,manifestText,initial,lib,sha256){
 must(typeof sha256==="function","missing exact digest implementation");
 must(sha256(oldText)===OLD_SHA,"old analysis byte mismatch");
 must(sha256(manifestText)===UNIT_MANIFEST_SHA,"accepted unit gate byte mismatch");
 must(initial===0||initial===1,"bad initial carry");
 const old=JSON.parse(oldText),gate=JSON.parse(manifestText);
 must(gate.status==="STRICT_LEAN_BUILD_KERNEL_REPLAY_AND_AXIOM_AUDIT_PASS","unaccepted unit gate");
 must(gate.official_replay.requested===4&&gate.official_replay.rechecked===4&&
  gate.official_replay.accepted_unchanged===0,"incomplete unit replay");
 for(const [mod,src,obj] of [
  ["StrictBands",STRICT_SOURCE,STRICT_OBJECT],["GainOne",GAIN_SOURCE,GAIN_OBJECT]]){
  const pin=gate.verified_sources_and_objects["P196.NeutralNineBoundaryClock."+mod];
  must(pin&&pin.source_sha256===src&&pin.object_sha256===obj&&pin.object_bytes>0,
   "wrong actual proof object");
 }
 must(lib.STATE_SOURCE_SHA256===old.formal_gate.state_source_sha256&&
  lib.TAIL_DATA_SOURCE_SHA256===old.formal_gate.tail_data_source_sha256,"old predicate source mismatch");
 must(old.formal_gate.moves76.length===76&&
  old.formal_gate.moves76.every((m,i)=>m===lib.MOVES76[i]),"actual moves mismatch");
 const saved=old.results.find(x=>x.initial_carry===initial);
 must(saved&&saved.edge_phase_dictionary_indices.length===228,"old result missing");
 const carries=[initial];
 for(let t=0;t<228;t++)carries.push(t%2===0?1-carries[t]:carries[t]);
 must(carries[228]===initial,"true carry closure mismatch");
 const states=Array.from({length:228},(_,t)=>Array.from({length:100},(_,id)=>{
  const c=carries[t],base=t%2===0?(c===0?4:10):(c===0?0:14);
  const st={run:Math.floor(id/5),defect:base+id%5,carry:c};
  must(lib.goodBoundary(t,st),"old state numbering mismatch");return st;
 }));
 let removed=0,retained=0;
 const adjacency=saved.edge_phase_dictionary_indices.map((di,t)=>{
  must(Number.isSafeInteger(di)&&di>=0&&di<saved.edge_dictionary_hex.length,"bad dictionary index");
  const row=saved.edge_dictionary_hex[di];
  must(row.length===100,"bad saved row width");
  return row.map((hex,u)=>{
   must(typeof hex==="string"&&/^[0-9a-f]+$/.test(hex),"bad saved edge encoding");
   const bits=BigInt("0x"+hex);
   must(bits>=0n&&bits<(1n<<100n),"bad saved mask");
   let out=0n;
   for(const v of lib.ids(bits)){
    const a=states[t][u],b=states[(t+1)%228][v],m=lib.MOVES76[t%76];
    must(lib.boundaryEdge(t,a,b,m),"saved edge violates original actual relation");
    if(stricter(t,a)&&stricter((t+1)%228,b)&&
       (t%2===0||b.run!==a.run+m+1)){
      out|=1n<<BigInt(v);retained++;
    }else removed++;
   }
   return out;
  });
 });
 const roots=BigInt("0x"+saved.summary.closed_roots_hex);
 must(roots>=0n&&roots<(1n<<100n),"bad saved root mask");
 return {graph:{sizes:Array(228).fill(100),adjacency,states,carries},
  rootMask:roots,binding:{old_analysis_sha256:OLD_SHA,unit_manifest_sha256:UNIT_MANIFEST_SHA,
   initial_carry:initial,strict_source_sha256:STRICT_SOURCE,gain_source_sha256:GAIN_SOURCE,
   original_move76:lib.MOVES76.slice(),removed_edges:removed,retained_edges:retained},
  scope:"Necessary projection only. Nonempty walks are not physical cap witnesses."};
}
return {OLD_SHA,UNIT_MANIFEST_SHA,stricter,refine};
}
