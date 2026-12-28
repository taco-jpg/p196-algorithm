function runGrowingOneFreeAuthor(R) {
  const {H,U}=new Function(R.utility+"return {H,U};")();
  const raw=R.parts.map((p,i)=>{if(H.textPin(p).git_blob!==R.manifest.parts[i].git_blob)throw Error("input part "+i);return p;}).join("");
  if(H.textPin(raw).git_blob!==R.manifest.whole.git_blob)throw Error("whole input");
  if(H.textPin(R.checker).git_blob!==R.checker_pin.git_blob)throw Error("checker pin");
  return new Function(R.checker+"return authorGrowingOneFreePorts21;")()(JSON.parse(raw));
}
