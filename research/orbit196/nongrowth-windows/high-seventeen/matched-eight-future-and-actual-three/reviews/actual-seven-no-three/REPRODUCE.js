function reproduce(checkerRaw,inputRaw){
  const api=new Function(checkerRaw+"\nreturn {U,reviewSevenThreeActualExclusion};")();
  const expected={
  "checker": {
    "bytes": 59696,
    "sha256": "15effaa010f2c3f66459293e5177ccfc2005078bb92548227825a9b58260d4d8",
    "git_blob": "410e4c83c64b0ab418a377fea5833fb6991e19e3"
  },
  "input": {
    "bytes": 2545570,
    "sha256": "cd7238cd5afbe04282f315bcc72e82bc664ef7ee851fd7b36c927a7c0ebb9cf3",
    "git_blob": "956bce3edc89c31b030d259b98e32b62a05470a0"
  },
  "report": {
    "bytes": 774625,
    "sha256": "dd2029404dd14886c29ab6ac9b9a31492e48db83de48be317b70fc2919c4f6ff",
    "git_blob": "62d6d12a7b858f358fb3ef2942c8e8d3e791c4b7"
  }
};
  const pinEqual=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
  if(!pinEqual(api.U.pin(checkerRaw),expected.checker))throw Error("Checker identity mismatch");
  if(!pinEqual(api.U.pin(inputRaw),expected.input))throw Error("Input identity mismatch");
  const reports=[0,1].map(()=>JSON.stringify(api.reviewSevenThreeActualExclusion(JSON.parse(inputRaw)),null,2)+"\n");
  if(reports[0]!==reports[1])throw Error("Whole reports differ");
  if(!pinEqual(api.U.pin(reports[0]),expected.report))throw Error("Report identity mismatch");
  return reports[0];
}
