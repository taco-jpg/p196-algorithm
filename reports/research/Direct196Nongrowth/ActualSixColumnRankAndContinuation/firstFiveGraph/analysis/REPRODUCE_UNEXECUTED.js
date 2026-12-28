return function reproduce(files) {
 "use strict";
 const expected={"input":{"bytes":344698,"sha256":"344668f533bce77f078b7d53538d53d1bc9acb9ed39fbee648983a1446de3406","git_blob":"cf4b626c1073a294bfd6e77c47f487d0bdc32d95","genuine_create":true,"full_readback":true,"reader":387},"checker":{"bytes":8435,"sha256":"6d54142534138af0bda2367dae1d4d05315f4a7696b87576ae294e444905d2d7","git_blob":"fc39c01f372b1c4dfd936d5488b44fb6e278b6ad","genuine_create":true,"full_readback":true,"reader":387},"utilities":{"bytes":7001,"sha256":"e9a4f5b848fd73389a48408b7d6ee3ae93d0ccf5a1f2d6a91c7458e687538bab","git_blob":"89da3b031051d72373381be425247c1a4c677310"}};
 const {H}=new Function(files.utilities+";return {H};")();
 for(const id of ["input","checker","utilities"]){const got=H.textPin(files[id]);for(const field of ["bytes","sha256","git_blob"])if(got[field]!==expected[id][field])throw Error(id+" identity mismatch "+field);}
 const analyze=new Function(files.checker+";return analyze;")();
 return JSON.stringify(analyze(JSON.parse(files.input),H),null,2)+"\n";
};
