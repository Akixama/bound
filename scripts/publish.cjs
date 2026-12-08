const fs = require('node:fs');
const path = require('node:path');
const root = path.resolve(__dirname, '..');
fs.copyFileSync(path.join(root, 'dist', 'src', 'shell.html'), path.join(root, 'index.html'));
