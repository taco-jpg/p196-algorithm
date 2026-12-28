return function reproduce(files) {
  "use strict";
  const expected={"input":{"bytes":395521,"sha256":"848dc80a0b7cf538afe42d3c3f187531b5e22d6dd4e65ba5bca69fdd80bbc7b3","git_blob":"2bf3433df5a07bc82270b90fa52d4e8c10fde629","genuine_create":true,"full_readback":true,"reader":387},"checker":{"bytes":21394,"sha256":"fd471301439ddb7557391ec4f66f19356526d515bec9eb3a5a116e6217a00a62","git_blob":"7aabe3a081097eff7c719bda6268f07da681231a","genuine_create":true,"full_readback":true,"reader":387},"utilities":{"bytes":7001,"sha256":"e9a4f5b848fd73389a48408b7d6ee3ae93d0ccf5a1f2d6a91c7458e687538bab","git_blob":"89da3b031051d72373381be425247c1a4c677310"}};
  const utilities=files.utilities;
  const {H,U}=new Function(utilities+";return {H,U};")();
  for(const name of ["input","checker","utilities"]){
    const got=H.textPin(files[name]),want=expected[name];
    for(const k of ["bytes","sha256","git_blob"])if(got[k]!==want[k])throw Error(name+" identity mismatch: "+k);
  }
  const review=new Function(files.checker+";return review;")();
  return JSON.stringify(review(JSON.parse(files.input),H,U),null,2)+"\n";
};
