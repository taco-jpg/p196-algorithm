function reproduceReview(files){
 const D=new Function(files["streaming_digests.js"]+"\nreturn makeStreamingDigests;")()();
 const hash=new Function("D",files["hash_text.js"]+"\nreturn hashText;")(D),memo=new Map();
 const H=t=>{if(!memo.has(t))memo.set(t,hash(t));return memo.get(t);};
 const restore=new Function(files["restore_inputs.js"]+"\nreturn restoreInput;")();
 const I=restore(JSON.parse(files["REVIEW_INPUTS.json"]),files);
 const PY=new Function(files["python_regions.js"]+"\nreturn pythonRegions;")();
 const parse=new Function(files["declarations.js"]+"\nreturn declarations;")();
 const source=new Function(files["check_source_contracts.js"]+"\nreturn checkPreparedSourceContracts;")();
 const selection=new Function(files["reconstruct_selection.js"]+"\nreturn expectedSourceSelection;")();
 const check=new Function(files["check_current_controls.js"]+"\nreturn reviewCurrentFive;")();
 return check(I,H,PY,parse,source,selection);
}

