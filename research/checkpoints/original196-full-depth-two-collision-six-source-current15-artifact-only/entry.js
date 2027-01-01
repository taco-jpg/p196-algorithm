'use strict';
const {spawn} = require('node:child_process');
const path = require('node:path');
const root = __dirname;
const child = spawn('python3', ['-u', path.join(root, 'controller.py'), path.join(root, 'MANIFEST.json')], {
  cwd: root,
  env: {...process.env, FFBA_NODE_BINARY: process.execPath},
  stdio: 'inherit',
  shell: false,
});
for (const sig of ['SIGTERM', 'SIGINT']) {
  process.on(sig, () => { if (!child.killed) child.kill(sig); });
}
child.on('error', () => {
  process.stderr.write('The reviewed controller process could not start.\n');
  process.exitCode = 1;
});
child.on('exit', (code, signal) => {
  process.exitCode = Number.isInteger(code) ? code : 1;
});
