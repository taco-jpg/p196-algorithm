function reconstructFifteenHistory(parents, endpoint, guarded=false) {
 const selected=guarded?endpoint.guarded:endpoint.raw;
 if(selected===null)throw Error("No guarded path for this endpoint");
 const ref=selected==="raw"?endpoint.raw:selected;
 const p=parents[ref.parent];if(!p)throw Error("Missing exact cut6 parent");
 const useGuard=guarded&&selected!=="raw";
 const inputs=(useGuard?p.guardedInputs:p.rawInputs).concat([ref.inputs]);
 const states=(useGuard?p.guardedHistory:p.rawHistory).concat([endpoint.codes]);
 if(inputs.length!==7||states.length!==8)throw Error("Seven-step history length");
 return{inputs,states};
}
