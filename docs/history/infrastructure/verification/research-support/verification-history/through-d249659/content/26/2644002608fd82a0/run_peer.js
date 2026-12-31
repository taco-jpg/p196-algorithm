"use strict";
const fs=require("fs"),crypto=require("crypto");
const {check}=require("./check_successor_peer.js");
const pin=s=>{const b=Buffer.from(s,"utf8");const git=Buffer.concat([Buffer.from("blob "+b.length,"utf8"),Buffer.from([0]),b]);return {bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(git).digest("hex")};};
const I=JSON.parse(fs.readFileSync(process.argv[2]||"peer_inputs.json","utf8"));
const out=check(I,{pin});process.stdout.write(JSON.stringify(out,null,2)+"\n");process.exitCode=out.failed?1:0;
