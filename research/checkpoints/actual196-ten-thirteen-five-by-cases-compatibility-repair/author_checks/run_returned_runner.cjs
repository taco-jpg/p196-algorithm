"use strict";
function reproduce(files){const hm={exports:{}};new Function("module",files["hash_runtime.cjs"])(hm);const cm={exports:{}};new Function("module",files["check_current.cjs"])(cm);return cm.exports.checkCurrent(JSON.parse(files["INPUTS.json"]),hm.exports.H);}
module.exports={reproduce};
