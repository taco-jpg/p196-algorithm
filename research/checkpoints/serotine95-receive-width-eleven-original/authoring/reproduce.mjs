import {readFileSync} from "node:fs";
import {execFileSync} from "node:child_process";
import {createHash} from "node:crypto";
import {fileURLToPath} from "node:url";
import {resolve} from "node:path";
import {checkWidthElevenReceiver,hydrateWidthElevenInputs} from "./check_receiver.mjs";
import {checkWidthElevenBinding} from "../binding/check_binding.mjs";
const directory=fileURLToPath(new URL(".",import.meta.url)),repository=process.argv[2];
if(!repository)throw Error("Usage: node reproduce.mjs /path/to/existing/repository");
const read=name=>readFileSync(resolve(directory,name),"utf8"),digest=(algorithm,bytes)=>createHash(algorithm).update(bytes).digest("hex");
function H(text){const bytes=Buffer.from(text,"utf8");return {bytes:bytes.length,sha256:digest("sha256",bytes),git_blob:digest("sha1",Buffer.concat([Buffer.from("blob "+bytes.length+"\0"),bytes]))};}
const manifest=JSON.parse(read("INPUT_REFERENCES.json")),bodies={},git=args=>execFileSync("git",["-C",repository,...args],{encoding:"utf8",maxBuffer:16*1024*1024});
for(const r of manifest.references){
 if(!/^[a-f0-9]{40}$/.test(r.commit)||/ORIGINAL_LOG|\.olean$|\.zip$|\.tar\.gz$/.test(r.path))throw Error("Unexpected input reference");
 bodies[r.key]=git(["show",r.commit+":"+r.path]);
}
const core=manifest.source_core,tree=git(["rev-parse",core.commit+"^{tree}"]).trim(),parents=git(["show","-s","--format=%P",core.commit]).trim().split(/\s+/).filter(Boolean);
if(tree!==core.tree||JSON.stringify(parents)!==JSON.stringify([core.parent]))throw Error("Actual source-core metadata differs");
const I=hydrateWidthElevenInputs(manifest,bodies,H),author=checkWidthElevenReceiver(I,H);
if(JSON.stringify(author)!==JSON.stringify(JSON.parse(read("AUTHOR_CHECKS.json"))))throw Error("Author output differs");
const delta=JSON.parse(read("../binding/BINDING_DELTA.json")),bound={...I.current};
for(const frame of delta.file_frames)bound[frame.path]=read("../"+frame.path);
const binding=checkWidthElevenBinding(delta,I.current,bound,JSON.parse(read("../binding/BOUND_FILE_MANIFEST.json")),H);
if(JSON.stringify(binding)!==JSON.stringify(JSON.parse(read("../binding/BINDING_CHECKS.json"))))throw Error("Binding output differs");
process.stdout.write(JSON.stringify({author,binding},null,2)+"\n");
