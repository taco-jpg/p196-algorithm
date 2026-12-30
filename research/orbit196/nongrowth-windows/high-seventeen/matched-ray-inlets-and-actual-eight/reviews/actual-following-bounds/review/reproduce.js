async function reproduce(loadBlob){
  const checker=await loadBlob("a3529a35c81cf40799e7b15ad5db39955edb11a1");
  const input=await loadBlob("3c789bdb570bbad833300dff1488ce9400ba5d05");
  const {U,reviewFollowingBounds}=new Function(checker+"\nreturn {U,reviewFollowingBounds};")();
  const expectedChecker={bytes:46662,sha256:"fae97e1083186359e9af4f5409391a2c714718c09791d269f8ff37a8b71babe6",git_blob:"a3529a35c81cf40799e7b15ad5db39955edb11a1"};
  const expectedInput={bytes:2503705,sha256:"da3180adf071fbb8e703896c4c8897619b2a97ecc815ed3b8d642df562ccd137",git_blob:"3c789bdb570bbad833300dff1488ce9400ba5d05"};
  for(const[raw,p]of[[checker,expectedChecker],[input,expectedInput]]){
    const got=U.pin(raw);for(const key of["bytes","sha256","git_blob"])if(got[key]!==p[key])throw Error("Reproduction input identity "+key);
  }
  const first=JSON.stringify(reviewFollowingBounds(JSON.parse(input)),null,2)+"\n";
  const second=JSON.stringify(reviewFollowingBounds(JSON.parse(input)),null,2)+"\n";
  if(first!==second)throw Error("Whole reports differ");
  const expected={bytes:153426,sha256:"53b62acf4a1b0a241845fd89c43ab0fa2ffc3d45053dce4dd04a17f8e72a3126",git_blob:"7b0f076276c679f59b2ea79e1858c611b448918d"};
  const got=U.pin(first);for(const key of["bytes","sha256","git_blob"])if(got[key]!==expected[key])throw Error("Reproduction report identity "+key);
  return first;
}
