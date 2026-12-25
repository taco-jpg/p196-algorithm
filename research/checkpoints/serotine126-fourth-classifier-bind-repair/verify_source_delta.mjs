import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import crypto from 'node:crypto';

const root = path.dirname(fileURLToPath(import.meta.url));
const read = p => fs.readFileSync(path.join(root, p), 'utf8');
const delta = JSON.parse(read('SOURCE_DELTA.json'));
const source = read('sources/OuterElevenNineFourthColumnClassifier.lean.txt');
const audit = read('sources/ImportedAudit.lean.txt');
const requireCheck = (ok, message) => { if (!ok) throw new Error(message); };
const sha256 = s => crypto.createHash('sha256').update(s, 'utf8').digest('hex');
const gitBlob = s => crypto.createHash('sha1')
  .update('blob ' + Buffer.byteLength(s, 'utf8') + '\\0'.replace('\\0', String.fromCharCode(0)))
  .update(s, 'utf8').digest('hex');
const checkPin = (s, pin) => {
  requireCheck(Buffer.byteLength(s, 'utf8') === pin.bytes, 'byte count');
  requireCheck(sha256(s) === pin.sha256, 'SHA256');
  requireCheck(gitBlob(s) === pin.git_blob, 'Git blob');
};
checkPin(source, delta.revised);
checkPin(audit, delta.audit);
let original = '', cursor = 0;
for (const p of delta.patches) {
  requireCheck(p.revised_offset >= cursor, 'overlapping revised patches');
  requireCheck(source.slice(p.revised_offset, p.revised_offset + p.new.length) === p.new,
    'new patch bytes: ' + p.label);
  original += source.slice(cursor, p.revised_offset) + p.old;
  cursor = p.revised_offset + p.new.length;
}
original += source.slice(cursor);
checkPin(original, delta.original);
let forward = ''; cursor = 0;
for (const p of delta.patches) {
  requireCheck(p.original_offset >= cursor, 'overlapping original patches');
  requireCheck(original.slice(p.original_offset, p.original_offset + p.old.length) === p.old,
    'old patch bytes: ' + p.label);
  forward += original.slice(cursor, p.original_offset) + p.new;
  cursor = p.original_offset + p.old.length;
}
forward += original.slice(cursor);
requireCheck(forward === source, 'whole forward reconstruction');
const publicType = s => {
  const declaration = s.indexOf('\n' + 'theorem candidate_support\n') + 1;
  requireCheck(declaration > 0, 'exact public declaration');
  return s.slice(s.indexOf('(', declaration), s.indexOf(' := by', declaration));
};
const example = audit.indexOf('example ');
const auditType = audit.slice(audit.indexOf('(', example), audit.indexOf(' :=', example));
requireCheck(publicType(source) === publicType(original), 'unchanged full public type');
requireCheck(publicType(source) === auditType, 'complete imported type equality');
const prefix = original.slice(0, original.indexOf('private def Classified'));
requireCheck(source.startsWith(prefix), 'unchanged original public definitions');
for (const pattern of [/^import .*$/gm, /^set_option .*$/gm, /^#print axioms .*$/gm]) {
  requireCheck(JSON.stringify(source.match(pattern)) === JSON.stringify(original.match(pattern)),
    'unchanged imports/options/axiom query');
}
requireCheck(delta.patch_count === 5 && delta.patches.length === 5, 'fixed patch count');
console.log(JSON.stringify({
  status: 'EXACT_TEXTUAL_RECONSTRUCTION_PASS_NOT_NATIVE_VERIFICATION',
  patches: delta.patches.length,
  source_sha256: sha256(source),
  audit_sha256: sha256(audit),
  native_calls: 0
}, null, 2));
