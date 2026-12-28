return function reproduce(files) {
 "use strict";
 const expected={"input":{"bytes":78920,"sha256":"913ef0c018883bba0f2d728d2ee3cd313130b56afcb09ffb81474a0bfa7d058c","git_blob":"686fcd0e4d4f3ac11e53294678ebbbd8989280ef","genuine_create":true,"full_readback":true,"reader":387},"checker":{"bytes":24712,"sha256":"5adb809597de17883c9b76ebf4798e2eafdeadf6b568c06eba53aa0ec9cf2d38","git_blob":"32a0eadf64a2cf52fd24c4a8e646e7c2937e8dd8","genuine_create":true,"full_readback":true,"reader":387},"utilities":{"bytes":7001,"sha256":"e9a4f5b848fd73389a48408b7d6ee3ae93d0ccf5a1f2d6a91c7458e687538bab","git_blob":"89da3b031051d72373381be425247c1a4c677310"}};
 const {H,U}=new Function(files.utilities+";return {H,U};")();
 for(const id of ["input","checker","utilities"]){const got=H.textPin(files[id]);for(const field of ["bytes","sha256","git_blob"])if(got[field]!==expected[id][field])throw Error(id+" identity mismatch "+field);}
 const review=new Function(files.checker+";return review;")();
 return JSON.stringify(review(JSON.parse(files.input),H,U),null,2)+"\n";
};
