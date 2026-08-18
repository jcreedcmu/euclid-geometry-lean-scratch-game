import { defineConfig } from 'vite'
import react from '@vitejs/plugin-react-swc'
import svgr from "vite-plugin-svgr"


// https://vitejs.dev/config/
export default defineConfig({
  // mathjax-full normally discovers this with eval('require'), which is not
  // available in a browser ESM bundle. ProofWidgets/Penrose only needs the
  // version constant here.
  define: {
    PACKAGE_VERSION: JSON.stringify('3.2.1'),
  },
  optimizeDeps: {
    exclude: ['Projects'],
    // Penrose's optimizer uses top-level await during dependency prebundling.
    esbuildOptions: {
      target: 'esnext',
    },
  },
  build: {
    // Relative to the root
    // Note: This has to match the path in `server/index.mjs` and in `tsconfig.json`
    outDir: 'client/dist',
    // Penrose's WASM optimizer initializes with top-level await.
    target: 'esnext',
  },
  plugins: [
    react(),
    svgr({
      // svgr options: https://react-svgr.com/docs/options/
      svgrOptions: { exportType: "default", ref: true, svgo: false, titleProp: true },
       include: "**/*.svg",
      }),
  ],
  publicDir: "client/public/",
  base: "/", // setting this to `/leanweb/` means the server is now accessible at `localhost:3000/leanweb`
  server: {
    port: 3000,
    proxy: {
      '/websocket': {
        target: 'ws://localhost:8080',
        ws: true
      },
      '/api': {
        target: 'http://localhost:8080',
      },
    }
  },
})
